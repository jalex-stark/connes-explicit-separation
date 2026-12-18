module

public import Connes.CrownEnergy

@[expose] public section
/-!
# Positive words in inverse generators

The list order is the multiplication order. The action of the last
letter is applied first. A uniform estimate for all such words will
let us choose a new averaging direction at each step.
-/
namespace MIPStar.Connes.WordPush

open Crown ThomGame.Analysis
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d} {X Y Z : CMatrix d} {r e : ℝ}

def word (U : Fin h → UnitaryMatrix d) (w : List (Fin h)) : UnitaryMatrix d :=
  (w.map fun i => (U i)⁻¹).prod

@[simp] theorem nil : word U [] = 1 := rfl

@[simp] theorem cons (w : List (Fin h)) (i : Fin h) :
    word U (i::w) = (U i)⁻¹ * word U w := rfl

@[simp] theorem append_one (w : List (Fin h)) (i : Fin h) :
    word U (w ++ [i]) = word U w * (U i)⁻¹ := by simp [word]

@[simp] theorem act_one (X : CMatrix d) : act (1 : UnitaryMatrix d) X = X := by
  change (1:CMatrix d)*X*star (1:CMatrix d) = X
  rw [one_mul,star_one,mul_one]

theorem word_disp (u : ∀ i, disp (U i) X ≤ r) (w : List (Fin h)) :
    disp (word U w) X ≤ w.length*r := by
  induction w with
  | nil => simp [disp,hsNorm_zero]
  | cons i w ih =>
    rw [cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    refine (disp_mul _ _ _).trans ?_
    rw [disp_inv]
    linarith only [u i,ih]

end
end MIPStar.Connes.WordPush
