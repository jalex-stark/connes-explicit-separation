import Connes.Phase3Obstruction.EmberSteps

/-! Use the two endpoint displacements next to the signed charge
from RaySigns. Collection follows RayTransport. -/
namespace MIPStar.Connes.Phase3Obstruction.Ember
open RootSOS RootSOS.Witness Microstate ConnesRound ConnesALT AltPort Matrix ShearSharp Finset
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
variable {d : ℕ} (U : Fin 6 → UnitaryMatrix d) (X : CMatrix d) {ε : ℝ}
variable (hc : Ray.Prices U (uCost d) ε) (hx : matrixOpNorm X ≤ 1)

include hc hx in
theorem cell (h : cert.Rows) (i j : Idx) :
    cert.coeff i j * score X (ev U (cert.product i j)) -
      cert.coeff i j * score X (ev U (readWord (cert.label i j) 4)) ≤
        (∑ k : Fin 6, ((Ray.charge i j * uses k (names i j):ℕ):ℝ) * step X (U k))*ε := by
  rcases (h.link i j).valid with hz | hp
  · simp [Ray.charge, coeff, hz]
  have hw := Ray.walkBound U (uCost d) hc (cert.product i j) (cert.path i j) (cert.count i j)
  rw [hp, (uCost d).symm] at hw
  have b := bothCost U X (cert.product i j) (readWord (cert.label i j) 4)
  have f := (diff X hx _ _).trans (mul_le_mul b hw (hs_nonneg _)
    ((add_nonneg (step_nonneg _ _) (step_nonneg _ _)).trans b))
  rw [← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left f (abs_nonneg _)).trans_eq ?_
  simp only [Ray.charge,Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs,names,mul_assoc,
    ← mul_sum]
  ring

include hc hx in
theorem collect (h : cert.Rows) :
    (∑ i : Idx, ∑ j : Idx, (cert.coeff i j : ℝ) *
      score X ((ev U (cert.basis i))⁻¹ * ev U (cert.basis j))) ≤
        (∑ k : Fin 6, (weight k : ℝ) * step X (U k))*ε := by
  have t := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ)
    fun j _ => cell U X hc hx h i j
  simp only [sum_sub_distrib, ← sum_mul, product, ev_red, ev_append, ev_rev] at t
  rw [h.collect (fun r => score X (ev U (readWord r 4))), sub_zero] at t
  apply t.trans_eq
  congr 1
  simp only [weight,Nat.cast_sum,sum_mul]
  symm
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

#print axioms collect
end
end MIPStar.Connes.Phase3Obstruction.Ember
