import Connes.Phase3Obstruction.SolarCounts

/-! Keep both endpoint lengths when comparing the two squared
displacements, so each signed letter pays its own displacement. -/
namespace MIPStar.Connes.Phase3Obstruction.Solar
open RootSOS RootSOS.Witness Microstate ConnesRound ConnesALT AltPort Matrix ShearSharp Finset
open scoped Matrix.Norms.L2Operator
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
variable {d : ℕ} (U : Fin 6 → UnitaryMatrix d) (X : CMatrix d)

theorem letterCost (i : ℕ) : step X (letter U i) ≤ step X (U (index i)) := by
  unfold letter
  split
  next h =>
    exact le_of_eq (congrArg (fun k => step X (U k)) (Fin.ext (Nat.mod_eq_of_lt h).symm))
  split
  next h =>
    have m : i%6 = i-6 := by omega
    rw [step_inv]
    exact le_of_eq (congrArg (fun k => step X (U k)) (Fin.ext m.symm))
  rw [step_one]
  exact step_nonneg _ _

theorem wordCost (w : Word) : step X (ev U w) ≤
    ∑ k : Fin 6, (uses k w:ℝ) * step X (U k) := by
  induction w with
  | nil => simp [ev_nil,step_one,uses]
  | cons l w ih =>
    rw [ev_cons]
    apply (step_mul _ _ _).trans
    have t := add_le_add (letterCost U X l) ih
    simpa only [uses,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,add_mul,ite_mul,
      one_mul,zero_mul,sum_add_distrib,sum_ite_eq,mem_univ,if_true] using t

theorem bothCost (w v : Word) : step X (ev U w) + step X (ev U v) ≤
    ∑ k : Fin 6, (uses k (w ++ v):ℝ) * step X (U k) := by
  have e (k : Fin 6) : uses k (w ++ v) = uses k w + uses k v := by
    induction w with
    | nil => simp [uses]
    | cons l w ih => simp only [List.cons_append,uses,ih,add_assoc]
  simp only [e,Nat.cast_add,add_mul,sum_add_distrib]
  exact add_le_add (wordCost U X _) (wordCost U X _)

theorem count (w : Word) : ∑ k : Fin 6, uses k w = w.length := by
  induction w with
  | nil => simp [uses]
  | cons l w ih =>
    simp only [uses,sum_add_distrib,sum_ite_eq,mem_univ,if_true,ih,List.length_cons,add_comm]

theorem square (w v : Word) :
    (step X (ev U w) + step X (ev U v)) ^ 2 ≤
      ((w ++ v).length:ℝ) * ∑ k : Fin 6, (uses k (w ++ v):ℝ) * step X (U k)^2 := by
  let f := fun k : Fin 6 => Real.sqrt (uses k (w++v))
  have t := sum_mul_sq_le_sq_mul_sq univ f (fun k => f k * step X (U k))
  have h (k : Fin 6) : f k ^ 2 = (uses k (w++v):ℝ) := Real.sq_sqrt (by positivity)
  have r : ∑ k : Fin 6, (uses k (w++v):ℝ) = ((w++v).length:ℝ) := by
    rw [← Nat.cast_sum,count]
  simp only [←mul_assoc,←sq,mul_pow,h,r] at t
  exact (pow_le_pow_left₀ (add_nonneg (step_nonneg _ _) (step_nonneg _ _)) (bothCost U X w v) 2).trans t

#print axioms square
end
end MIPStar.Connes.Phase3Obstruction.Solar
