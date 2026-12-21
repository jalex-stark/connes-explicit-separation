import Connes.Prism.Advance

/-! Combining the recovery stages before applying the directional program. -/
namespace MIPStar.Connes.Prism

open Matrix AltPort Square Trit Clip Cross Crown
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d k l w n t a b u : ℕ} {δ : ℝ} {T : Rect d k} {Q : Clip.Bits w k}
  {X : Fin l → Obs d} {s : Scheme l w} {f : Plan l w}

theorem spare (g : Registers T Q δ) (p : Pin w) (a : ℕ) :
    Made g a ⟨p,[]⟩ := by
  have t := g.left_proj p
  refine ⟨trit t t le_rfl,?_,?_⟩
  · rw [trit_act]
    exact (g.agree p).mono (by linarith only [price_base g.nonneg a,g.nonneg])
  · simp

end
end MIPStar.Connes.Prism
