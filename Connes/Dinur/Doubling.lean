import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Scalar consequences of the comparison budget in CLOSED.md. -/
namespace MIPStar.Connes.Dinur.Doubling
open Finset Real
noncomputable section
set_option maxHeartbeats 2400000

abbrev Cell := Fin 5 × Fin 4

def price (i : Cell) : ℝ :=
  ![![3,2,2,1],![4,3,2,0],![2,2,2,0],![4,0,0,0],![0,1,0,1]] i.1 i.2

def mass (i : Cell) : ℝ :=
  ![4,4,3,3,2] i.1 * ![3,2,2,1] i.2 / 128

theorem sums :
    (∑ i, price i ^ 2) = 77 ∧
    (∑ i, mass i) = 1 ∧
    (∑ i, price i ^ 2 / mass i) = 10672/9 := by
  norm_num [Fintype.sum_prod_type,Fin.sum_univ_succ,price,mass]

theorem costs {e : Cell → ℝ} {loss ε : ℝ} (loss0 : 0 ≤ loss)
    (transfer : ε ≤ ((3/2)*(∑ i, price i*e i))^2)
    (budget : (51/1024)*(∑ i, e i^2) ≤ loss) :
    ε ≤ 4096*loss := by
  have cs := univ.sum_mul_sq_le_sq_mul_sq price e
  rw [sums.1] at cs
  linarith only [transfer,budget,cs,loss0]

theorem weighted {e : Cell → ℝ} {loss ε : ℝ} (loss0 : 0 ≤ loss)
    (transfer : ε ≤ ((29/20)*(∑ i, price i*e i))^2)
    (budget : (∑ i, mass i * e i^2) ≤ loss) :
    ε ≤ 2500*loss := by
  have pos (i : Cell) : 0 < mass i := by
    rcases i with ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> norm_num [mass]
  have cs : (∑ i, price i*e i)^2 ≤ (∑ i, price i^2/mass i) * ∑ i, mass i*e i^2 :=
    univ.sum_sq_le_sum_mul_sum_of_sq_eq_mul
      (fun i _ => div_nonneg (sq_nonneg _) (pos i).le)
      (fun i _ => mul_nonneg (pos i).le (sq_nonneg _))
      (fun i _ => by field_simp [(pos i).ne'])
  rw [sums.2.2] at cs
  linarith only [transfer,budget,cs,loss0]

theorem constants :
    (4:ℝ)*(32/63)/(1-1/63) ≤ (29/20)^2 ∧
    (2:ℝ) ≤ (29/20)^2 ∧ (29:ℝ)/20 ≤ 3/2 ∧
    (2:ℝ)^17/(9*4096) ≥ 4*log 2 ∧ (2:ℝ)^16/(9*2500) ≥ 4*log 2 := by
  norm_num
  constructor <;> linarith only [log_two_lt_d9]

theorem double {a ε : ℝ} (ha : 4*log 2 ≤ a) (hε : 0 ≤ ε) :
    min (2*ε) (1/2) ≤ 1-exp (-(a*ε)) := by
  have e2 : exp (-(log 2)) = 1/2 := by rw [exp_neg,exp_log (by norm_num),one_div]
  have l : 0 ≤ log 2 := log_nonneg (by norm_num)
  by_cases h : ε ≤ 1/4
  · have g : exp (-(a*ε)) ≤ exp (4*ε*(-log 2) + (1-4*ε)*0) := by
      apply exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_right ha hε]
    have t : exp (4*ε*(-log 2)+(1-4*ε)*0) ≤
        4*ε*exp (-log 2) + (1-4*ε)*exp 0 :=
      convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) (by linarith) (by linarith) (by ring)
    rw [e2,exp_zero] at t
    exact (min_le_left _ _).trans (by linarith only [g,t])
  · have g : exp (-(a*ε)) ≤ exp (-(log 2)) := by
      apply exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_right ha hε,h,l]
    exact (min_le_right _ _).trans (by linarith only [g,e2])

#print axioms sums
#print axioms costs
#print axioms weighted
#print axioms constants
#print axioms double
end
end MIPStar.Connes.Dinur.Doubling
