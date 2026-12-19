import Connes.Phase3Obstruction.FarePrice

/-! Evaluate the weighted shear price using the signed cost at
each endpoint, averaged with the checked rational coefficients. -/
namespace MIPStar.Connes.Phase3Obstruction.Fare
open AltPort Crown Weighted FiveSharp Accel Hinge Finset
open RootSOS RootSOS.Witness
set_option maxHeartbeats 750000
set_option maxRecDepth 12000
noncomputable section
variable {d : ℕ} {X D : CMatrix d} {ε L : ℝ} {B : Base d}

def site (p : Site) : ℝ := fee (cert.path p.1 p.2) (cert.count p.1 p.2)

theorem mean : ∑ p : Site, coef p * site p ^ 2 ≤ 87000000 := by
  have h (p : Site) : coef p * site p ^ 2 = charge p.1 p.2 / (1211873520:ℝ) := by
    unfold coef site charge
    push_cast
    ring
  simp only [h]
  rw [←sum_div,Fintype.sum_prod_type,squares]
  norm_num

def shearRate (ε L : ℝ) : ℝ := 1/2 * (5*87000000*ε^2+5*L)

theorem shearBound (u : Raw B D ε) (h : Tuned D X L) : shearPrice B X ≤ shearRate ε L := by
  change 1/2*toll B.shears X ≤ _
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/2)
  rw [toll_eq]
  have m (p : Site) :
      coef p * probe (endpoints B.shears p) X ≤
        (5*ε^2) * (coef p * site p ^ 2) + coef p * (5*L) := by
    apply (mul_le_mul_of_nonneg_left (h.middle (endpointsTight u p)) (coef_pos p)).trans_eq
    change coef p * (5*(site p*ε)^2+5*L) = _
    ring
  apply (sum_le_sum (s:=univ) fun p _ => m p).trans
  rw [sum_add_distrib,←mul_sum,←sum_mul,coef_sum]
  linarith only [mul_le_mul_of_nonneg_left mean (sq_nonneg ε)]

#print axioms shearBound
end
end MIPStar.Connes.Phase3Obstruction.Fare
