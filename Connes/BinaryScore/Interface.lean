import LeanMipstar.Game.Basic

/-! A perfect strategy with one binary copy of each Alice event. -/
namespace MIPStar.Connes.BinaryScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

def bits {m : ℕ} (h : m=2) : Bool ≃ Fin m :=
  finTwoEquiv.symm.trans (finCongr h.symm)

def Mirror {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [DecidableEq A] (G : Game X Y A B) (e : Bool ≃ B) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (S : CoStrategy X (Y ⊕ X × A) A B H),
    (∀ x y a b, G.w x y ≠ 0 → G.V x y a b = false → S.corr x (.inl y) a b = 0) ∧
    ∀ x i a b, decide (a = i) ≠ e.symm b → S.corr x (.inr (x,i)) a b = 0

#print axioms bits
#print axioms Mirror
end MIPStar.Connes.BinaryScore
