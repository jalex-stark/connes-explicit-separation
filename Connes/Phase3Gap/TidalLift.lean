import Connes.Phase3Gap.RillSaber

/-! Quantitative powers for direct comparisons. Using the right
endpoint of each relation avoids carrying a long conjugating word. -/
namespace MIPStar.Connes.Phase3Gap.Tidal
open Square Crest
noncomputable section
variable {d k a b : ℕ} {η : ℝ} {T : Rect d k} {x u y : U d} {z : U k}

theorem repeatRight (q : Bound T η a x y) (m : Moves T η b y z) (n : ℕ) :
    Bound T η (n*(a+2*b)) (x^n) (y^n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero,zero_mul]
    exact Bound.same _ _ _
  | succ n ih =>
    rw [pow_succ,pow_succ, Nat.succ_mul,show n*(a+2*b)+(a+2*b) = n*(a+2*b)+2*b+a by omega]
    exact (ih.symm.mul q.symm m).symm

theorem repeatConj (q : Bound T η a (u*x*u⁻¹) y) (m : Moves T η b y z) (n : ℕ) :
    Bound T η (n*(a+2*b)) (u*x^n*u⁻¹) (y^n) := by
  have g := repeatRight q m n
  rwa [show (u*x*u⁻¹)^n = u*x^n*u⁻¹ by
    clear g
    induction n with
    | zero => rw [pow_zero,pow_zero,mul_one,mul_inv_cancel]
    | succ n ih =>
      rw [pow_succ,ih,pow_succ]
      group] at g

theorem march (q : Bound T η a (u*x) (x*u)) (m : Moves T η b x z) (n : ℕ) :
    Bound T η (n*(a+2*b)) (u*x^n) (x^n*u) := by
  induction n with
  | zero =>
    rw [pow_zero,mul_one,one_mul,zero_mul]
    exact Bound.same _ _ _
  | succ n ih =>
    have s := ih.right m
    rw [mul_assoc,mul_assoc] at s
    rw [pow_succ, mul_assoc (x^n) x u, Nat.succ_mul,
      show n*(a+2*b)+(a+2*b) = n*(a+2*b)+2*b+a by omega]
    exact s.trans (q.left _)

#print axioms repeatRight
#print axioms repeatConj
#print axioms march
end
end MIPStar.Connes.Phase3Gap.Tidal
