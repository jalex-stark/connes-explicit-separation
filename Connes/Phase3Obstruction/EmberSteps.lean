import Connes.Phase3Obstruction.EmberCounts

/-! Keep both endpoint lengths when comparing the two squared
displacements, so each signed letter pays its own displacement. -/
namespace MIPStar.Connes.Phase3Obstruction.Ember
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

def score (X : CMatrix d) (g : UnitaryMatrix d) := pair (ad X 1) (ad X g)

theorem diff (hx : matrixOpNorm X ≤ 1) (g h : UnitaryMatrix d) :
    |score X g - score X h| ≤ (step X g + step X h) * (uCost d).dist g h := by
  have b := mul_le_mul_of_nonneg_left (step_lip X hx g h)
    (add_nonneg (step_nonneg X g) (step_nonneg X h))
  rw [score,score,←step_coefficient,←step_coefficient,sub_sub_sub_cancel_left,abs_sub_comm,
    ←sub_div,sq_sub_sq,abs_div,abs_mul,abs_of_nonneg (add_nonneg (step_nonneg X g) (step_nonneg X h)),
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [b]

#print axioms bothCost
#print axioms diff
end
end MIPStar.Connes.Phase3Obstruction.Ember
