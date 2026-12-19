import Connes.Phase3Small.Weights

/-! Cauchy estimates using the squared norm of all nine sign charges.
In the shift budget just one charge occurs twice. -/
namespace MIPStar.Connes.Phase3Small
open Square Matrix AltPort Finset
noncomputable section
variable {δ : ℝ} {ρ : J → J → ℝ}

def energy (ρ : J → J → ℝ) := ∑ j, ∑ i, (ρ i j)^2

theorem cauchy (h : energy ρ ≤ 4*δ^2) (w : J → J → ℝ) :
    (∑ j,∑ i, w i j * ρ i j)^2 ≤ energy w * (4*δ^2) := by
  have t := sum_mul_sq_le_sq_mul_sq univ (fun p : J × J => w p.2 p.1)
    (fun p => ρ p.2 p.1)
  simp only [Fintype.sum_prod_type] at t
  exact t.trans (mul_le_mul_of_nonneg_left h
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _))

theorem shift_cost (hd : 0 ≤ δ) (h : energy ρ ≤ 4*δ^2) (j : J) :
    massCost ρ + ρ 0 j ≤ 7*δ := by
  let w (a b : J) := (1:ℝ) + (if a=0 then if b=j then 1 else 0 else 0)
  have v := cauchy h w
  have m : energy w = 12 := by
    fin_cases j <;> simp +decide [energy,w,Fin.sum_univ_three] <;> norm_num
  rw [m] at v
  have z : (∑ b, ∑ a, w a b * ρ a b) = massCost ρ + ρ 0 j := by
    simp [w,add_mul,ite_mul,sum_add_distrib,massCost,colCost]
  rw [z] at v
  nlinarith only [v,hd,sq_nonneg δ]

theorem col_cost (hd : 0 ≤ δ) (h : energy ρ ≤ 4*δ^2) (j : J) :
    colCost ρ j ≤ 7/2*δ := by
  let w (_ b : J) := (if b=j then 1 else (0:ℝ))
  have v := cauchy h w
  have m : energy w = 3 := by
    fin_cases j <;> simp +decide [energy,w]
  rw [m] at v
  have z : (∑ b, ∑ a, w a b * ρ a b) = colCost ρ j := by
    rw [sum_comm]
    simp [w,ite_mul,colCost]
  rw [z] at v
  nlinarith only [v,hd,sq_nonneg δ]

theorem row_cost (hd : 0 ≤ δ) (h : energy ρ ≤ 4*δ^2) :
    rowCost ρ ≤ 7/2*δ := by
  let w (a _ : J) := (if a=0 then 1 else (0:ℝ))
  have v := cauchy h w
  have m : energy w = 3 := by
    simp +decide [energy,w]
  rw [m] at v
  have z : (∑ b, ∑ a, w a b * ρ a b) = rowCost ρ := by
    simp [w,ite_mul,rowCost]
  rw [z] at v
  nlinarith only [v,hd,sq_nonneg δ]

#print axioms shift_cost
#print axioms col_cost
#print axioms row_cost
end
end MIPStar.Connes.Phase3Small
