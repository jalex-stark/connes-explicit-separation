import Connes.PinScore.Setup

/-! Deleting unused questions on both sides at once, for arbitrary binary games. -/
namespace MIPStar.Connes.PinBalance

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open PinScore

variable {X Y Z W : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
    (G : Game X Y Bit Bit) (f : Z → X) (g : W → Y)

structure Support : Prop where
  first : Function.Injective f
  second : Function.Injective g
  used : ∀ x y, G.w x y ≠ 0 → x ∈ Set.range f ∧ y ∈ Set.range g

noncomputable def trim : Game Z W Bit Bit where
  w z w := G.w (f z) (g w)
  w_nonneg _ _ := G.w_nonneg _ _
  V z w := G.V (f z) (g w)

namespace Support

private theorem sum {X Z : Type} [Fintype X] [Fintype Z] {e : Z → X}
    (h : Function.Injective e) (F : X → ℝ) (hf : ∀ x ∉ Set.range e, F x = 0) :
    (∑ z, F (e z)) = ∑ x, F x := by
  classical
  rw [← Finset.sum_image (f:=F) (g:=e) h.injOn]
  exact Finset.sum_subset (Finset.subset_univ _) (fun x _ n => hf x (by simpa using n))

variable (h : Support G f g)
include h

theorem both (F : X → Y → ℝ) (hf : ∀ x y, G.w x y = 0 → F x y = 0) :
    (∑ z, ∑ w, F (f z) (g w)) = ∑ x, ∑ y, F x y := by
  refine Eq.trans ?_ (sum h.first (fun x => ∑ y, F x y) ?_)
  · refine Finset.sum_congr rfl fun z _ => sum h.second (F (f z)) (fun y hn => hf _ _ ?_)
    exact Classical.byContradiction fun hw => hn (h.used _ _ hw).2
  · intro x hn
    exact Finset.sum_eq_zero fun y _ => hf _ _ (Classical.byContradiction fun hw => hn (h.used _ _ hw).1)

theorem total : (trim G f g).total = G.total := both G f g h G.w (fun _ _ hx => hx)

theorem win {p : Corr X Y Bit Bit} {q : Corr Z W Bit Bit}
    (he : ∀ z w a b, p (f z) (g w) a b = q z w a b) :
    (trim G f g).winProb q = G.winProb p := by
  let F (x : X) (y : Y) := G.μ x y * ∑ a, ∑ b, if G.V x y a b then p x y a b else 0
  change _ = ∑ x, ∑ y, F x y
  rw [← both G f g h F (fun x y n => by simp [F,Game.μ,n])]
  simp only [Game.winProb,F,Game.μ,total G f g h,he]
  rfl

end Support

#print axioms Support.total
#print axioms Support.win
end MIPStar.Connes.PinBalance
