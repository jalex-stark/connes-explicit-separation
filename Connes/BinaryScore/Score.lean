import Connes.BinaryScore.Interface

/-! Scoring the binary event queries and the original predicates. -/
namespace MIPStar.Connes.BinaryScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [DecidableEq X] [DecidableEq A]

abbrev Transcript (X Y A B : Type) := Corr (X × A) (Y ⊕ X × A) Bool B

def predicate (G : Game X Y A B) (e : Bool ≃ B)
    (x : X × A) (y : Y ⊕ X × A) (a : Bool) (b : B) : Bool :=
  match y with
  | .inl y => !a || G.V x.1 y x.2 b
  | .inr z => if x.2 = z.2 then a && e.symm b else !(a && e.symm b)

noncomputable section
variable (G : Game X Y A B) (e : Bool ≃ B)

def verifier : Game (X × A) (Y ⊕ X × A) Bool B where
  w x y := match y with
  | .inl y => 4 * G.w x.1 y
  | .inr z => if x.1 = z.1 then 5 * ∑ y, G.w x.1 y else 0
  w_nonneg x y := by
    cases y
    · exact mul_nonneg (by norm_num) (G.w_nonneg _ _)
    · dsimp
      split
      · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => G.w_nonneg _ _)
      · exact le_rfl
  V := predicate G e

def yes (p : Transcript X Y A B) (x : X) (i j : A) :=
  p (x,i) (.inr (x,j)) true (e true)

def penalty (p : Transcript X Y A B) (x : X) :=
  1 + (∑ i, ∑ j, yes e p x i j) - 2 * ∑ i, yes e p x i i

def direct (p : Transcript X Y A B) (x : X) (y : Y) :=
  ∑ i, ∑ b, if G.V x y i b then 0 else p (x,i) (.inl y) true b

def reject (V : A → B → Bool) (p : A → B → ℝ) :=
  ∑ i, ∑ b, if V i b then 0 else p i b

def cost (p : Corr X Y A B) := ∑ x, ∑ y, G.w x y * reject (G.V x y) (p x y)

end

#print axioms predicate
#print axioms verifier
#print axioms penalty
end MIPStar.Connes.BinaryScore
