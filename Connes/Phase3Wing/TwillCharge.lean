import Connes.Phase3Small.OrbitTransfer
import Connes.Phase3Small.Account

/-! Sum the coefficients of the whole transfer before applying Cauchy.
Only one selected column and one largest bit of the first row intervene. -/
namespace MIPStar.Connes.Phase3Wing.Twill.Opt
open Square Matrix AltPort Finset Phase3Small
noncomputable section
variable {δ : ℝ} {ρ : J → J → ℝ}
set_option maxHeartbeats 2500000
set_option maxRecDepth 32768

def charge (j m a b : J) : ℝ :=
  1433 + (if a=0 then if b=j then 3082 else 0 else 0) +
    (if b=m then 1132 else 0) + (if a=0 then 566 else 0)

theorem ceiling (j m : J) : energy (charge j m) ≤ 67965777 := by
  fin_cases j <;> fin_cases m <;>
    simp +decide [energy,charge,Fin.sum_univ_three] <;> norm_num

theorem bill (j m : J) (ρ : J → J → ℝ) :
    Orbit.drift ((massCost ρ+ρ 0 j)/2) (ρ 0 j/2) (colCost ρ m+rowCost ρ/2) =
      201/40000*(∑ b,∑ a, charge j m a b * ρ a b) := by
  have one : (∑ b,∑ a, (if b=m then (1132:ℝ) else 0)*ρ a b) = 1132*colCost ρ m := by
    rw [sum_comm]
    simp [ite_mul,colCost,mul_sum]
  simp only [charge,add_mul,sum_add_distrib,one]
  simp [ite_mul,← mul_sum,Orbit.drift,Orbit.cost,massCost,rowCost,colCost]
  ring

theorem price (p : 0 ≤ δ) (h : energy ρ ≤ 4*δ^2) (j m : J) :
    Orbit.drift ((massCost ρ+ρ 0 j)/2) (ρ 0 j/2) (colCost ρ m+rowCost ρ/2) ≤ 83*δ := by
  rw [bill]
  have v := (cauchy h (charge j m)).trans (mul_le_mul_of_nonneg_right (ceiling j m)
    (by positivity : 0 ≤ 4*δ^2))
  nlinarith only [v,p,sq_nonneg δ]

#print axioms price
end
end MIPStar.Connes.Phase3Wing.Twill.Opt
