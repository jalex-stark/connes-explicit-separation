import Deprecated.Connes.Phase3Obstruction.Metered
import Deprecated.Connes.Phase3Obstruction.QuotaRate
import Deprecated.Connes.Phase3Obstruction.Dusk

/-! Accumulate travel for trajectories with decreasing charges,
and check their individual squared energy updates. -/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Weighted Hinge
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 690000
set_option maxRecDepth 12000
variable {d n : ℕ} [NeZero d] {B : Base d} {X P Q : CMatrix d}
variable {r k e q l j z f w b : ℕ} {a t : ℝ}

structure Timed (B : Base d) (n : ℕ) (P Q : CMatrix d) (r k e q l : ℕ) : Prop where
  proj : IsStarProjection Q
  energy : Real.sqrt (cost B.G Q) ≤ e * budget r (hsNorm P)
  mass : Quotas B n k (q * budget r (hsNorm P)) Q
  near : hsNorm (P-Q) ≤ budget l (hsNorm P)

def Caravan (B : Base d) (n k j : ℕ) (t : ℝ) (X : CMatrix d) : Prop :=
  ∀ i < j, Metered B n (level (k-i)*t) ((Weighted.block B n ^ i) X)

theorem Timed.path (h : Timed B n P Q r k e q l)
    (hn : n = 150000) (hr : r ≤ 165) (hq : 1 ≤ q) :
    Caravan B n k k (q * budget r (hsNorm P)) Q := by
  have ha := hsNorm_nonneg P
  have hu : Q ≤ 1 := sub_nonneg.mp h.proj.one_sub_nonneg
  have hs : hsNorm Q ≤ 2 * hsNorm P := by
    rw [two_mul]
    exact (hs_triangle P Q).trans (add_le_add_right (h.near.trans (budget_self _ ha)) _)
  intro i hi
  have v := (sound_block B n).pow i
  have hp := v.pos h.proj.nonneg
  have hw := v.le_one hu
  have a := h.mass.shift hi.le
  refine ⟨?_,a.ordered hp,a.after hp (by omega),hp,hw⟩
  have ht : (level (k-i):ℝ) * (q * budget r (hsNorm P)) =
      budget r (level (k-i) * (q*hsNorm P)) := by unfold Weighted.budget; ring
  have m := a.fleet hp
  rw [ht] at m ⊢
  have lt := levelPos (k-i)
  apply m.inputs hn hr (by omega) (by positivity) hp hw
  apply ((v.hs Q).trans hs).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (le_mul_of_one_le_left ha (by exact_mod_cast hq : (1:ℝ) ≤ q)).trans
    (le_mul_of_one_le_left (by positivity) (by exact_mod_cast levelOne (k-i)))

theorem Metered.reduce (h : Metered B n t X) :
    Real.sqrt (cost B.G (Weighted.block B n X)) ≤ Real.sqrt (cost B.G X)/64 + 2^24*t := by
  have p := h.pos
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity, by
    linarith only [h.gain,sq_nonneg (Real.sqrt (cost B.G X)/64 - 15000000*t),
      mul_nonneg (Real.sqrt_nonneg (cost B.G X)) p,sq_nonneg t]⟩

theorem Caravan.travel (h : Caravan B n k j t X) (ht : 0 ≤ t) :
    hsNorm (X - (Weighted.block B n ^ j) X) +
      88*Real.sqrt (cost B.G ((Weighted.block B n ^ j) X)) ≤
      88*Real.sqrt (cost B.G X) + j*((103000+88*2^24)*(level k*t)) := by
  induction j with
  | zero =>
    rw [pow_zero,Module.End.one_apply,sub_self,hsNorm_zero,zero_add,Nat.cast_zero,zero_mul,add_zero]
  | succ j ih =>
    have y := ih fun i hi => h i (by omega)
    have c := h j (by omega)
    have a : level (k-j)*t ≤ level k*t :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (levelMono (Nat.sub_le _ _))) ht
    rw [pow_succ',Module.End.mul_apply,Nat.cast_succ]
    linarith only [c.movement,c.reduce,y,a,Real.sqrt_nonneg (cost B.G ((Weighted.block B n ^ j) X)),
      triangle X ((Weighted.block B n ^ j) X) (Weighted.block B n ((Weighted.block B n ^ j) X))]

def provisioned (k j e q : ℕ) := 88*e + j*((103000+88*2^24)*(level k*q))

theorem caravanTravel (hc : Caravan B n k j (q*a) X) (ha : 0 ≤ a)
    (he : Real.sqrt (cost B.G X) ≤ e*a) :
    hsNorm (X - (Weighted.block B n ^ j) X) ≤ provisioned k j e q * a := by
  apply le_trans (le_add_of_nonneg_right (by positivity) |>.trans (hc.travel (by positivity)))
  unfold provisioned
  push_cast
  linarith only [he]

def budgetRuns (k q e z : ℕ) : List ℕ → Bool
  | [] => e == z
  | x::xs => decide (980000*e*(level k*q) + 2^32*(level k*q)^2 ≤ x^2) &&
      budgetRuns (k-1) q x z xs

theorem scaledStep {w : ℕ} (h : 980000*e*q + 2^32*q^2 ≤ w^2) (ha : 0 ≤ a) :
    980000*(e*a)*(q*a) + 2^32*(q*a)^2 ≤ (w*a)^2 := by
  have m : (980000:ℝ)*e*q + 2^32*(q:ℝ)^2 ≤ (w:ℝ)^2 := by exact_mod_cast h
  convert mul_le_mul_of_nonneg_right m (sq_nonneg a) using 1 <;> ring

theorem checkedTravel (xs : List ℕ) (h : budgetRuns k q e z xs = true)
    (hc : Caravan B n k xs.length (q*a) X) (ha : 0 ≤ a)
    (he : Real.sqrt (cost B.G X) ≤ e*a) :
    Real.sqrt (cost B.G ((Weighted.block B n ^ xs.length) X)) ≤ z*a := by
  induction xs generalizing X e k with
  | nil =>
    simp only [budgetRuns, beq_iff_eq] at h
    simpa only [List.length_nil,pow_zero,Module.End.one_apply,h] using he
  | cons w xs ih =>
    rw [budgetRuns,Bool.and_eq_true,decide_eq_true_eq] at h
    have step := (hc 0 (Nat.succ_pos _)).gain
    rw [pow_zero,Module.End.one_apply,Nat.sub_zero,← mul_assoc (level k : ℝ) (q:ℝ) a,← Nat.cast_mul] at step
    rw [List.length_cons,pow_succ,Module.End.mul_apply]
    apply ih h.2 _ _
    · intro i hi
      have hh := hc (i+1) (Nat.succ_lt_succ hi)
      rwa [pow_succ,Module.End.mul_apply,show k-(i+1)=k-1-i by omega] at hh
    · apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, step.trans ((add_le_add_left ?_ _).trans (scaledStep h.1 ha))⟩
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left he (by norm_num)) (by positivity)

#print axioms caravanTravel
#print axioms checkedTravel
end MIPStar.Connes.Phase3Obstruction
