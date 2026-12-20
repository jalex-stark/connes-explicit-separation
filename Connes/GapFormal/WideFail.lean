import Connes.GapFormal.WideAcross

/-! costrank.tex. Readout of a whole nearest word and its local deviation. -/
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

variable (ρ : Reports F)
variable (g : Label F)

/-- Choose the exact polynomial restriction of a legal raw label (sec:directions). -/
def answer (w : Lines F) : Answer F := (g.prop w.2 w.1).letters.choose

omit [Fintype F] in
/-- The line through a point passes through it at the specified parameter (sec:directions). -/
lemma line_point (x : V F) (s : V F × F) : run (through x s) s.2 = x := by
  rw [through,run]
  exact sub_add_cancel _ _
/-- Probability of reporting a different polynomial on a raw line (sec:directions). -/
def failure (w : Lines F) := 1-(ρ w).w (answer g w)
/-- Mean probability of raw line failure (sec:directions). -/
def tau := (Lns).E (failure ρ g)
/-- Probability of missing the label at a raw point (sec:directions). -/
def zeta (x : V F) := 1-(pointLaw ρ x).w (g.val x)

omit [Fintype F] in
/-- Evaluating the chosen answer gives the label's point value (sec:directions). -/
lemma reads (w : Lines F) (t : F) : readAt t (answer g w) = g.val (run w t) :=
  (g.prop w.2 w.1).letters.choose_spec t

/-- Raw line failure is nonnegative (sec:directions). -/
lemma fail_nn (w : Lines F) : 0 ≤ failure ρ g w := sub_nonneg.mpr (weight_max _ _)
/-- Raw line failure is at most one (sec:directions). -/
lemma fail_cap (w : Lines F) : failure ρ g w ≤ 1 := sub_le_self _ ((ρ w).pos _)
/-- Its mean is nonnegative (sec:directions). -/
lemma tau_nn : 0 ≤ tau ρ g := (Lns).nn (fail_nn ρ g)
/-- Its mean is at most one (sec:directions). -/
lemma tau_cap : tau ρ g ≤ 1 := ((Lns).mono (fail_cap ρ g)).trans ((Lns).const _).le
/-- Raw point failure is nonnegative (sec:directions). -/
lemma zeta_nn (x : V F) : 0 ≤ zeta ρ g x := sub_nonneg.mpr (weight_max _ _)

/-- Point failure is bounded by conditional line failure (sec:directions). -/
lemma zeta_le (x : V F) : zeta ρ g x ≤ across (failure ρ g) x := by
  unfold zeta across failure
  rw [Draw.sub,Draw.const]
  apply sub_le_sub_left
  change _ ≤ (Dirs).E (fun s => (nearby ρ x s).w (g.val x))
  refine (Dirs).mono fun s => ?_
  have e := atom_le (ρ (through x s)) (readAt s.2) (answer g (through x s))
  rw [reads,line_point] at e
  exact e

/-- Point agreement is at least one minus mean line failure (sec:directions). -/
lemma hit_tau : 1-tau ρ g ≤ hit ρ g.val := by
  have k := (Pts).mono (zeta_le ρ g)
  rw [across_mean] at k
  unfold zeta at k
  rw [Draw.sub,Draw.const] at k
  unfold tau hit
  linarith only [k]

/-- Wrong line answers remain wrong at most parameters (sec:directions). -/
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

/-- Bound the variation of the conditional raw line error (sec:directions). -/
lemma fail_var (q : Fintype.card F = 2^18) :
    Moving.variance (Pts) (across (failure ρ g)) ≤ W.s₀*tau ρ g := by
  refine (across_var (failure ρ g) q).trans (mul_le_mul_of_nonneg_left ?_
    (by norm_num [W.s₀]))
  refine (sub_le_self _ (sq_nonneg _)).trans ((Lns).mono fun w => ?_)
  rw [pow_two]
  exact mul_le_of_le_one_right (fail_nn ρ g w) (fail_cap ρ g w)

/-- Control its mean absolute deviation by the raw incidence radius (sec:directions). -/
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


#print axioms hit_tau
#print axioms zeta_lower
#print axioms fail_deviation
end MIPStar.GapFormal.ScalePrice.Wide
