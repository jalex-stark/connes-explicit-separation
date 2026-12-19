import Connes.Phase3Obstruction.Chain
import Connes.Phase3Obstruction.Middle

/-!
The schedule keeps integer multiples of a single unit budget,
including after each recut. Hinge.Account.run allows that change
of scale because the starting norm is bounded at the new scale.
Compare HingeSchedule.lean for the dyadic schedule.
-/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Weighted Hinge
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {d n : ℕ} [NeZero d] {B : Base d} {P Q : CMatrix d}
variable {r k e q l j z f w b : ℕ}

structure Stage (B : Base d) (n : ℕ) (P Q : CMatrix d) (r k e q l : ℕ) : Prop where
  proj : IsStarProjection Q
  energy : Real.sqrt (cost B.G Q) ≤ e * budget r (hsNorm P)
  mass : Account B n k (q * budget r (hsNorm P)) Q
  near : hsNorm (P-Q) ≤ budget l (hsNorm P)

theorem Stage.run (h : Stage B n P Q r k e q l)
    (hn : n = 2^18) (hr : r ≤ 214) (hq : 1 ≤ q) :
    Run B n k (q * budget r (hsNorm P)) Q := by
  have ha := hsNorm_nonneg P
  have hu : Q ≤ 1 := sub_nonneg.mp h.proj.one_sub_nonneg
  have hs : hsNorm Q ≤ 2 * hsNorm P := by
    rw [two_mul]
    exact (hs_triangle P Q).trans (add_le_add_right (h.near.trans (budget_self _ ha)) _)
  have hm := h.mass
  have ht : (q:ℝ) * budget r (hsNorm P) = budget r (q*hsNorm P) := mul_left_comm _ _ _
  rw [ht] at hm ⊢
  exact hm.run hn hr (by positivity) h.proj.nonneg hu
    (hs.trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left ha (by exact_mod_cast hq)) (by norm_num)))

theorem scalarBound {a : ℝ} (ha : 0 ≤ a) (hk : k ≤ r) (he : e ≤ 2^(r-k)) :
    e * budget r a ≤ budget k a := by
  apply budget_scale (m:=r-k) ha _ (by omega)
  exact_mod_cast he

theorem Stage.advance (h : Stage B n P Q r k e q (l+1))
    (hn : n = 2^18) (xs : List ℕ)
    (ht : r ≤ 214 ∧ 1 ≤ q ∧ xs.length+j ≤ k ∧ valid q e z xs = true ∧
       b = travel xs.length e q ∧ 16*z ≤ b ∧ 10*z*b ≤ f^2 ∧ 3*q^2 ≤ w^2 ∧
       l+1 ≤ r ∧ 3*b ≤ 2^(r-(l+1))) :
    ∃ R, Stage B n P R r j f w l := by
  obtain ⟨hr,hq,hk,hv,hb,hz,hf,hw,hl,hm⟩ := ht
  subst b
  have ha := hsNorm_nonneg P
  let a := budget r (hsNorm P)
  have h₀ : 0 ≤ a := budget_nonneg _ ha
  have hc : Run B n xs.length (q*a) Q :=
    fun i hi => h.run hn hr hq i (by omega)
  have hx := ((sound_block B n).pow xs.length).pos h.proj.nonneg
  let b := travel xs.length e q
  have hz' : 16 * (z*a) ≤ b*a := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hz) h₀
  obtain ⟨R,hp,ho,hd,he⟩ := cutThird _ h.proj hx
    (chain xs hv hc h₀ h.energy) hz' (journey hc h.energy)
  refine ⟨R,hp,Real.sqrt_le_iff.mpr ⟨?_,he.trans ?_⟩,?_,?_⟩
  · exact mul_nonneg (by positivity) h₀
  · have m : 10*(z:ℝ)*b ≤ (f:ℝ)^2 := by exact_mod_cast hf
    change 10 * (z*a) * (b*a) ≤ (f*a)^2
    convert mul_le_mul_of_nonneg_right m (sq_nonneg a) using 1 <;> ring
  · apply recutThird (h.mass.shift (i:=xs.length) (j:=j) hk) ho
    have m : 3*(q:ℝ)^2 ≤ (w:ℝ)^2 := by exact_mod_cast hw
    rw [mul_pow,mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right m (sq_nonneg _)
  · apply (triangle _ Q _).trans
    have step : hsNorm (Q-R) ≤ budget (l+1) (hsNorm P) := by
      apply hd.trans
      rw [← mul_assoc]
      have m := scalarBound ha hl hm
      push_cast at m
      exact m
    exact (add_le_add h.near step).trans_eq (budget_double _ _)

#print axioms Stage.advance
end MIPStar.Connes.Phase3Obstruction
