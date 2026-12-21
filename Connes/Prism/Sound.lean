import Connes.Prism.Path

/-! Amplitude budget and the rectangular game. -/
namespace MIPStar.Connes.Prism

open Matrix AltPort Square Trit Clip Crown Pack
noncomputable section
variable {d k l w n m a h b j r i t u : ℕ} {T : Rect d k} {δ η : ℝ}
  {Q : Clip.Bits w k} {X : Fin l → Obs d} {s : Scheme l w} {f : Plan l w}

def cost (r b t a : ℕ) := r+(b+13)+21+Cross.width t+a

theorem straight (n : 0 ≤ δ)
    (z : ∀ r ∈ rules s, ∀ i j, r.accept i j = false →
      size (face (X r.x) i*T*reply (Q r.y) j) ≤ δ) : Feed s f T X Q δ := by
  have e (y : Fin w) : Tested s T X y (Q y) δ := by
    intro r h w
    rw [← w]
    exact z r h
  refine ⟨n,fun y _ => e y,?_⟩
  intro y i j p q n g a b
  have u : 0 ≤ a := (rectHSNorm_nonneg _ _).trans b
  exact (e y).mono (by linarith)

end
end MIPStar.Connes.Prism
