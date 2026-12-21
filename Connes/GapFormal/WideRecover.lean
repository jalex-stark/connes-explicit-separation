import Connes.GapFormal.WideModes

/-! costlines.tex. The adjoint incidence average also contracts centered variance (sec:planes). -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Wide
open Signal (Draw)
open Wire Grove.Decode Finset SumTest
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {F A I : Type} [Field F] [Fintype F]
local notation "Par" => (Draw.uniform F)
local notation "δ₀" => Grove.Decode.miss
local notation "Pts" => (Draw.uniform (V F))
local notation "Lns" => (Draw.uniform (V F × V F))
local notation "Dirs" => (Draw.uniform (V F × F))
open Grove.Bill Real

variable {B : Type} [Fintype A] [Fintype B]

section
variable (g : Lines F → ℝ)

/-- Average a line observable over raw lines through a point. -/
def across (x : V F) := (Dirs).E fun s => g (through x s)

/-- Averaging over points recovers the mean line observable. -/
lemma across_mean : (Pts).E (across g) = (Lns).E g := by
  have k := incident (F:=F) (fun _ w _ => g w)
  simpa only [Draw.const] using k

/-- Control the variance of the point averages by the raw incidence estimate. -/
lemma across_var (q : Fintype.card F = 2^18) :
    Moving.variance (Pts) (across g) ≤ W.s₀*Moving.variance (Lns) g := by
  let f (w : Lines F) := (Par).E fun t => across g (run w t)
  have i : (Lns).E f = (Lns).E g := (points (F:=F) (across g)).trans (across_mean g)
  have j : (Lns).E (fun w => g w*f w) = (Pts).E (fun x => (across g x)^2) := by
    have k := incident (F:=F) (fun x w _ => g w*across g x)
    simp only [Draw.scale,Draw.scale'] at k
    exact k.symm.trans (Draw.cong _ fun _ => (sq _).symm)
  have v : Moving.variance (Lns) f = 1/262144 * Moving.variance (Pts) (across g) := by
    rw [Moving.variance,i,show (Lns).E (fun w => (f w)^2) = _ from
      along_second q (across g),across_mean,add_sub_cancel_left]
  have k := Curve.young (Lns) g f (by norm_num : (0:ℝ) < 1/262144)
  rw [j,i,← sq,v] at k
  have a := (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0:ℝ) ≤ 2)).trans k
  have b : Moving.variance (Pts) (across g) =
      (Pts).E (fun x => (across g x)^2)-((Lns).E g)^2 := by rw [Moving.variance,across_mean]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (by norm_num [W.s₀] : (1:ℝ)/262144 ≤ W.s₀) (variance_pos _ _))
  linarith only [a,b]

end

/-! costrank.tex. Readout of a whole nearest word and its local deviation (sec:directions). -/
section
variable (ρ : Reports F)
variable (g : Label F)

/-- Choose the exact polynomial restriction of a legal raw label. -/
def answer (w : Lines F) : Answer F := (g.prop w.2 w.1).letters.choose

omit [Fintype F] in
/-- The line through a point passes through it at the specified parameter. -/
lemma line_point (x : V F) (s : V F × F) : run (through x s) s.2 = x := by
  rw [through,run]
  exact sub_add_cancel _ _
/-- Probability of reporting a different polynomial on a raw line. -/
def failure (w : Lines F) := 1-(ρ w).w (answer g w)
/-- Mean probability of raw line failure. -/
def tau := (Lns).E (failure ρ g)
/-- Probability of missing the label at a raw point. -/
def zeta (x : V F) := 1-(pointLaw ρ x).w (g.val x)

omit [Fintype F] in
/-- Evaluating the chosen answer gives the label's point value. -/
lemma reads (w : Lines F) (t : F) : readAt t (answer g w) = g.val (run w t) :=
  (g.prop w.2 w.1).letters.choose_spec t

/-- Raw line failure is nonnegative. -/
lemma fail_nn (w : Lines F) : 0 ≤ failure ρ g w := sub_nonneg.mpr (weight_max _ _)
/-- Raw line failure is at most one. -/
lemma fail_cap (w : Lines F) : failure ρ g w ≤ 1 := sub_le_self _ ((ρ w).pos _)
/-- Its mean is nonnegative. -/
lemma tau_nn : 0 ≤ tau ρ g := (Lns).nn (fail_nn ρ g)
/-- Its mean is at most one. -/
lemma tau_cap : tau ρ g ≤ 1 := ((Lns).mono (fail_cap ρ g)).trans ((Lns).const _).le
/-- Raw point failure is nonnegative. -/
lemma zeta_nn (x : V F) : 0 ≤ zeta ρ g x := sub_nonneg.mpr (weight_max _ _)

/-- Point failure is bounded by conditional line failure. -/
lemma zeta_le (x : V F) : zeta ρ g x ≤ across (failure ρ g) x := by
  unfold zeta across failure
  rw [Draw.sub,Draw.const]
  apply sub_le_sub_left
  change _ ≤ (Dirs).E (fun s => (nearby ρ x s).w (g.val x))
  refine (Dirs).mono fun s => ?_
  have e := atom_le (ρ (through x s)) (readAt s.2) (answer g (through x s))
  rw [reads,line_point] at e
  exact e

/-- Point agreement is at least one minus mean line failure. -/
lemma hit_tau : 1-tau ρ g ≤ hit ρ g.val := by
  have k := (Pts).mono (zeta_le ρ g)
  rw [across_mean] at k
  unfold zeta at k
  rw [Draw.sub,Draw.const] at k
  unfold tau hit
  linarith only [k]

/-- Wrong line answers remain wrong at most parameters. -/
lemma zeta_lower (q : Fintype.card F = 2^18) :
    (1-Grove.Raw.err)*tau ρ g ≤ (Pts).E (zeta ρ g) := by
  have k (w : Lines F) : (1-Grove.Raw.err)*failure ρ g w ≤
      1 - (Par).E (fun t => (localLaw ρ w t).w (g.val (run w t))) := by
    have e := random_fibre (ρ w) (Par) readAt (small_collision q) (answer g w)
    simp only [reads] at e
    unfold failure
    change _ ≤ 1 - (Par).E (fun t => ((ρ w).map (readAt t)).w (g.val (run w t)))
    linarith only [e]
  have i := incident (fun x w t => (localLaw ρ w t).w (g.val x))
  have j := (Lns).mono k
  rw [Draw.scale,Draw.sub,Draw.const,← i] at j
  unfold zeta
  rw [Draw.sub,Draw.const]
  exact j

/-- Bound the variation of the conditional raw line error. -/
lemma fail_var (q : Fintype.card F = 2^18) :
    Moving.variance (Pts) (across (failure ρ g)) ≤ W.s₀*tau ρ g := by
  refine (across_var (failure ρ g) q).trans (mul_le_mul_of_nonneg_left ?_
    (by norm_num [W.s₀]))
  refine (sub_le_self _ (sq_nonneg _)).trans ((Lns).mono fun w => ?_)
  rw [pow_two]
  exact mul_le_of_le_one_right (fail_nn ρ g w) (fail_cap ρ g w)

/-- Control its mean absolute deviation by the raw incidence radius. -/
lemma fail_deviation (q : Fintype.card F = 2^18) :
    (Pts).E (fun x => |across (failure ρ g) x - tau ρ g|) ≤ radius := by
  have k := sub_nonneg.mp (variance_pos (Pts) (fun x => |across (failure ρ g) x - tau ρ g|))
  simp only [sq_abs] at k
  apply le_of_sq_le_sq _ rad_ok.1.le
  refine k.trans ?_
  have i := dist_moment (Pts) (across (failure ρ g))
  rw [across_mean] at i
  rw [tau,i]
  have e := fail_var ρ g q
  unfold Moving.variance at e
  rw [across_mean] at e
  exact e.trans ((mul_le_of_le_one_right (by norm_num [W.s₀]) (tau_cap ρ g)).trans rad_ok.2)

end

/-! Point and line failures give a density score for the low tariff branch (sec:directions). -/
section

/-- Effective separation after raw collision and incidence losses. -/
def edge := 1-Grove.Raw.err-W.s₀
variable (ρ : Reports F) (g : Label F)

/-- Bound point collision mass using proximity to the modes. -/
lemma compared (q : Fintype.card F = 2^18) :
    1-loss ρ ≤ 1-tau ρ g + (2*tau ρ g-1)*apart (Pts) (mode ρ) g.val +
      radius + Grove.Raw.err := by
  have k := (Pts).mono fun x => compare_symbol (pointLaw ρ x) (g.val x)
    (tau ρ g) _ (zeta_le ρ g x)
  change (Pts).E (fun x => mass (pointLaw ρ x).w) ≤
    (Pts).E (fun x => 1-tau ρ g + (2*tau ρ g-1)*δ₀ (mode ρ x) (g.val x) +
      |across (failure ρ g) x-tau ρ g|+(across (failure ρ g) x-zeta ρ g x)) at k
  rw [Draw.add,Draw.add,Draw.add,Draw.const,Draw.scale,Draw.sub,across_mean] at k
  have i : (Lns).E (failure ρ g) = tau ρ g := rfl
  rw [i] at k
  unfold loss apart
  linarith only [k,fail_deviation ρ g q,zeta_lower ρ g q,
    mul_le_of_le_one_right (by norm_num [Grove.Raw.err] : 0 ≤ Grove.Raw.err) (tau_cap ρ g)]

variable (q : Fintype.card F = 2^18)
include q

/-- The nearby raw label has mean line failure below one half. -/
lemma tau_lt (h : tariff ρ ≤ fee) (k : apart (Pts) (mode ρ) g.val ≤ 1/2) :
    tau ρ g < 1/2 := by
  by_contra! e
  have p : 0 ≤ 2*tau ρ g-1 := by linarith only [e]
  have i := compared ρ g q
  have j := (loss_le ρ).trans h
  unfold fee θ at j
  unfold radius Grove.Raw.err at i
  linarith only [i,j,mul_le_mul_of_nonneg_left k p]

/-- Bound the second point failure moment using conditional line failure. -/
lemma zeta_square : (Pts).E (fun x => (zeta ρ g x)^2) ≤ (tau ρ g)^2 + W.s₀*tau ρ g := by
  have e := fail_var ρ g q
  unfold Moving.variance at e
  rw [across_mean] at e
  have k := (Pts).mono fun x => pow_le_pow_left₀ (zeta_nn ρ g x) (zeta_le ρ g x) 2
  exact k.trans (by rw [add_comm]; exact sub_le_iff_le_add.mp e)

/-- Obtain the raw quadratic lower bound on point loss. -/
lemma quadratic : 2*tau ρ g*(edge-tau ρ g) ≤ loss ρ := by
  have i (x : V F) : 2*zeta ρ g x - 2*(zeta ρ g x)^2 ≤
      1-mass (pointLaw ρ x).w := by
    unfold zeta
    linarith only [two_classes (pointLaw ρ x) (g.val x)]
  have k := (Pts).mono i
  rw [Draw.sub,Draw.scale,Draw.scale,Draw.sub,Draw.const] at k
  unfold edge loss
  linarith only [zeta_lower ρ g q,zeta_square ρ g q,k]

end

/-! costdirections.tex eq:momentgoal, raw geometry without hashes. -/

/-- Pay the raw threshold using quadratic loss and gain at the complementary agreement. -/
lemma rate {t : ℝ} (p : 0 ≤ t) (b : t ≤ 1/2) :
    fee ≤ 2*t*(edge-t) + θ*κ₀*Grove.Score.gain (1-t) := by
  have k := Grove.Score.rate p b
  unfold Grove.Score.edge Grove.h at k
  unfold edge Grove.Raw.err fee
  unfold θ at k ⊢
  linarith only [b,k]

/-- Every raw report law with low tariff recovers a function legal on all affine lines. The loss
term may be charged to the measured collision and spread. -/
theorem recover (q : Fintype.card F = 2^18) (ρ : Reports F) (h : tariff ρ ≤ fee) :
    ∃ (g : Label F) (v : ℝ), 1/2 ≤ v ∧ v ≤ 1 ∧ v ≤ hit ρ g.val ∧
      fee ≤ loss ρ + θ*κ₀*Grove.Score.gain v := by
  obtain ⟨g,k⟩ := correct q (mode ρ) ((err_avg _).trans_lt (modes ρ q h))
  have a := tau_nn ρ g
  have b := tau_lt ρ g q h k
  refine ⟨g,1-tau ρ g,by linarith only [b],by linarith only [a],hit_tau ρ g,?_⟩
  exact (rate a b.le).trans (add_le_add (quadratic ρ g q) le_rfl)

end MIPStar.GapFormal.ScalePrice.Wide
