import LeanMipstar.Game.Basic

/-! Deleting questions of zero weight on the first side preserves aggregate scores. -/
namespace MIPStar.Connes.PinScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

variable {X Y Z A B : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype A] [Fintype B]
    (G : Game X Y A B) (f : Z → X)

structure RowsOnly : Prop where
  inj : Function.Injective f
  zero : ∀ x ∉ Set.range f, ∀ y, G.w x y = 0

namespace RowsOnly

noncomputable def trim : Game Z Y A B where
  w z := G.w (f z)
  w_nonneg _ _ := G.w_nonneg _ _
  V z := G.V (f z)

theorem sum (h : RowsOnly G f) (F : X → ℝ) (hf : ∀ x ∉ Set.range f, F x = 0) :
    (∑ z, F (f z)) = ∑ x, F x := by
  classical
  rw [← Finset.sum_image (f:=F) (g:=f) h.inj.injOn]
  exact Finset.sum_subset (Finset.subset_univ _) (fun x _ n => hf x (by simpa using n))

theorem total (h : RowsOnly G f) : (trim G f).total = G.total := by
  exact sum G f h (fun x => ∑ y, G.w x y)
    (fun x n => Finset.sum_eq_zero (fun y _ => h.zero x n y))

theorem win (h : RowsOnly G f) {p : Corr X Y A B} {q : Corr Z Y A B}
    (he : ∀ z y a b, p (f z) y a b = q z y a b) :
    (trim G f).winProb q = G.winProb p := by
  let F (x : X) := ∑ y, G.μ x y * ∑ a, ∑ b, if G.V x y a b then p x y a b else 0
  change _ = ∑ x, F x
  rw [← sum G f h F (fun x n => by simp [F,Game.μ,h.zero x n])]
  simp only [Game.winProb,F,Game.μ,total G f h,he]
  rfl

end RowsOnly

#print axioms RowsOnly.total
#print axioms RowsOnly.win
end MIPStar.Connes.PinScore
