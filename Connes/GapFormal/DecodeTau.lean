import Connes.GapFormal.RestoreAll

/-! costrank.tex, pointwise loss and normalized Hamming distance (sec:directions). -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 620000
set_option synthInstance.maxSize 4096
open scoped Classical

namespace Grove
open HS Channel Wire Leakage Real

variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]

namespace Decode
open Curve Bill

/-- Indicator of a mismatch between two values. -/
def miss {X : Type} (x y : X) : ℝ := if x = y then 0 else 1

/-- The mismatch indicator is nonnegative. -/
lemma miss_nn {X : Type} (x y : X) : 0 ≤ miss x y := by unfold miss; split <;> norm_num
/-- The mismatch indicator is at most one. -/
lemma miss_cap {X : Type} (x y : X) : miss x y ≤ 1 := by unfold miss; split <;> norm_num
/-- The mismatch indicator is symmetric. -/
lemma miss_swap {X : Type} (x y : X) : miss x y = miss y x := by simp only [miss,eq_comm]

/-- Mismatch satisfies the triangle inequality. -/
lemma miss_tri {X : Type} (x y z : X) : miss x z ≤ miss x y + miss y z := by
  by_cases h : x = y
  · subst x
    simp [miss]
  · refine (miss_cap x z).trans ?_
    rw [miss,if_neg h]
    exact le_add_of_nonneg_right (miss_nn _ _)

/-- Normalized disagreement under a specified sampling law. -/
def apart (p : Draw B) (f g : B → A) := p.E fun i => miss (f i) (g i)

/-- Collision mass is at most the largest probability. -/
lemma below_top [Nontrivial A] (p : Draw A) : mass p.w ≤ top p := by
  rw [← atom_mass]
  exact (p.mono (peak p.w)).trans (p.const _).le

/-- An atom outside a specified class is bounded by its complement. -/
lemma outside (p : Draw A) {i j : A} (h : i ≠ j) : p.w i ≤ 1-p.w j :=
  le_sub_iff_add_le.mpr ((pair_le p.w p.pos h).trans p.total.le)

/-- The coarser two-class collision loss is bounded by the original loss. -/
lemma two_classes (p : Draw A) (j : A) :
    2*(1-p.w j)*(1-(1-p.w j)) ≤ 1-mass p.w := by
  have k (i : A) : p.w i ≤ (1-p.w j)+(if i = j then 1 else 0)*(2*p.w j-1) := by
    by_cases h : i = j
    · rw [if_pos h,h]; linarith
    · rw [if_neg h,zero_mul,add_zero]; exact outside p h
  have u := p.mono k
  rw [atom_mass,p.add,p.const,p.scale',atom_self] at u
  linarith only [u]

/-! costrank.tex. A wrong report can still agree on a small set of parameters (sec:directions). -/
variable [Field F]
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)

variable (ρ : Reports F)
variable (g : Codes.Label F)

section

/-- Probability of a line report different from the label's restriction. -/
def failure (w : Line F) := 1-(ρ w).w (Codes.answer (some g) w)
/-- Mean line failure probability. -/
def tau := (Lns).E (failure ρ g)
/-- Point probability of missing the given label. -/
def zeta (x : Point F) := 1-(pointLaw ρ x).w (g.val x)

omit [Fintype F] in
/-- Reading the label's line answer gives its value on the line. -/
lemma reads (w : Line F) (t : F) : readAt t (Codes.answer (some g) w) = g.val (run w t) :=
  Codes.predicts (some g) w t

/-- Line failure is nonnegative. -/
lemma fail_nn (w : Line F) : 0 ≤ failure ρ g w := sub_nonneg.mpr (weight_max _ _)
/-- Line failure is at most one. -/
lemma fail_cap (w : Line F) : failure ρ g w ≤ 1 := sub_le_self _ ((ρ w).pos _)
/-- Mean line failure is nonnegative. -/
lemma tau_nn : 0 ≤ tau ρ g := (Lns).nn (fail_nn ρ g)
/-- Mean line failure is at most one. -/
lemma tau_cap : tau ρ g ≤ 1 := ((Lns).mono (fail_cap ρ g)).trans ((Lns).const _).le
/-- Point failure is nonnegative. -/
lemma zeta_nn (x : Point F) : 0 ≤ zeta ρ g x := sub_nonneg.mpr (weight_max _ _)

/-- Point failure is at most the incident average of line failures. -/
lemma zeta_le (x : Point F) : zeta ρ g x ≤ across (failure ρ g) x := by
  unfold zeta across failure
  rw [Draw.sub,Draw.const]
  apply sub_le_sub_left
  change _ ≤ (Par).E (fun s => (nearby ρ x s).w (g.val x))
  refine (Par).mono fun s => ?_
  have e := atom_le (ρ (name x s)) (readAt (x 0)) (Codes.answer (some g) (name x s))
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

end

/-! Conditional failure and discrepancies of evaluated predictions (sec:directions). -/

/-- The degree bound limits how often wrong reports can agree after evaluation. -/
lemma zeta_lower (q : Fintype.card F = 2^18) :
    (1-Grove.h)*tau ρ g ≤ (Pts).E (zeta ρ g) := by
  have k (w : Line F) : (1-Grove.h)*failure ρ g w ≤
      1 - (Par).E (fun t => (localLaw ρ w t).w (g.val (run w t))) := by
    have e := random_fibre (ρ w) (Par) readAt (small_collision q) (Codes.answer (some g) w)
    simp only [reads] at e
    unfold failure
    change _ ≤ 1 - (Par).E (fun t => ((ρ w).map (readAt t)).w (g.val (run w t)))
    linarith only [e]
  have i := incident (fun x w => (localLaw ρ w (x 0)).w (g.val x))
  simp only [param] at i
  have j := (Lns).mono k
  rw [Draw.scale,Draw.sub,Draw.const,← i] at j
  unfold zeta
  rw [Draw.sub,Draw.const]
  exact j

/-- Apply incidence to the variation of conditional line failure. -/
lemma fail_var [CharP F 2] (q : Fintype.card F = 2^18) :
    Moving.variance (Pts) (across (failure ρ g)) ≤ W.s₀*tau ρ g := by
  refine (across_var q (failure ρ g)).trans (mul_le_mul_of_nonneg_left ?_
    (by norm_num [W.s₀]))
  refine (sub_le_self _ (sq_nonneg _)).trans ((Lns).mono fun w => ?_)
  rw [pow_two]
  exact mul_le_of_le_one_right (fail_nn ρ g w) (fail_cap ρ g w)

/-- Bound mean absolute deviation of conditional failure by the incidence radius. -/
lemma fail_deviation [CharP F 2] (q : Fintype.card F = 2^18) :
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

/-! Compare the most probable symbol to a nearby label. -/

/-- Compare squared mass to the probability of a named symbol and the mode (sec:directions). -/
lemma compare_symbol [Nontrivial A] (p : Draw A) (j : A) (t a : ℝ) (h : 1-p.w j ≤ a) :
    mass p.w ≤ 1-t + (2*t-1)*miss (champion p.w) j + |a-t| + (a-(1-p.w j)) := by
  refine (below_top p).trans ?_
  unfold top miss
  by_cases e : champion p.w = j
  · rw [if_pos e,e]
    linarith only [neg_le_abs (a-t)]
  rw [if_neg e]
  linarith only [outside p e,h,le_abs_self (a-t)]

/-- Apply the symbol inequality to a label near the point modes (sec:directions). -/
lemma compared [CharP F 2] (q : Fintype.card F = 2^18) :
    1-loss ρ ≤ 1-tau ρ g + (2*tau ρ g-1)*apart (Pts) (mode ρ) g.val +
      radius + Grove.h := by
  have k := (Pts).mono fun x => compare_symbol (pointLaw ρ x) (g.val x)
    (tau ρ g) _ (zeta_le ρ g x)
  change (Pts).E (fun x => mass (pointLaw ρ x).w) ≤
    (Pts).E (fun x => 1-tau ρ g + (2*tau ρ g-1)*miss (mode ρ x) (g.val x) +
      |across (failure ρ g) x-tau ρ g|+(across (failure ρ g) x-zeta ρ g x)) at k
  rw [Draw.add,Draw.add,Draw.add,Draw.const,Draw.scale,Draw.sub,across_mean] at k
  have i : (Lns).E (failure ρ g) = tau ρ g := rfl
  rw [i] at k
  unfold loss apart
  linarith only [k,fail_deviation ρ g q,zeta_lower ρ g q,
    mul_le_of_le_one_right Grove.h_pos.le (tau_cap ρ g)]

/-! costrank.tex and eq:momentgoal in costdirections.tex. -/
variable [CharP F 2] (q : Fintype.card F = 2^18)

include q

/-- A nearby legal label has mean report failure strictly below one half. -/
lemma tau_lt (h : tariff ρ ≤ θ) (k : apart (Pts) (mode ρ) g.val ≤ 1/2) :
    tau ρ g < 1/2 := by
  by_contra! e
  have p : 0 ≤ 2*tau ρ g-1 := by linarith only [e]
  have i := compared ρ g q
  have j := (loss_le ρ).trans h
  unfold θ at j
  unfold radius Grove.h at i
  linarith only [i,j,mul_le_mul_of_nonneg_left k p]

/-- Control the mean square of point failure by the first two line moments. -/
lemma zeta_square : (Pts).E (fun x => (zeta ρ g x)^2) ≤ (tau ρ g)^2 + W.s₀*tau ρ g := by
  have e := fail_var ρ g q
  unfold Moving.variance at e
  rw [across_mean] at e
  have k := (Pts).mono fun x => pow_le_pow_left₀ (zeta_nn ρ g x) (zeta_le ρ g x) 2
  exact k.trans (by rw [add_comm]; exact sub_le_iff_le_add.mp e)

/-- Relate the quadratic in mean line failure to point collision loss. -/
lemma quadratic : 2*tau ρ g*(Score.edge-tau ρ g) ≤ loss ρ := by
  have i (x : Point F) : 2*zeta ρ g x - 2*(zeta ρ g x)^2 ≤
      1-mass (pointLaw ρ x).w := by
    unfold zeta
    linarith only [two_classes (pointLaw ρ x) (g.val x)]
  have k := (Pts).mono i
  rw [Draw.sub,Draw.scale,Draw.scale,Draw.sub,Draw.const] at k
  unfold Score.edge loss
  linarith only [zeta_lower ρ g q,zeta_square ρ g q,k]

/-- A label sufficiently close to the modes gives classical recovery. -/
theorem recover_near (h : tariff ρ ≤ θ) (k : apart (Pts) (mode ρ) g.val ≤ 1/2) :
    Recovered ρ :=
  ⟨g,tau ρ g,tau_nn ρ g,tau_lt ρ g q h k,hit_tau ρ g,quadratic ρ g q⟩

end Decode
end Grove
end MIPStar.GapFormal.ScalePrice
