import Connes.Cross.Level
import Deprecated.Connes.Cross.Edges

/-! Declarations formerly in `Connes.Cross.Level` that no main theorem uses. -/

/-! Propagation budgets. Single-input steps add one unit while the two
branches have separate multiplicative costs. -/
namespace MIPStar.Connes.Cross

open Matrix AltPort Square Trit Clip
noncomputable section
variable {d k w l : ℕ} {T : Rect d k} {δ : ℝ}
  {Q : Clip.Bits w k} {g : Registers T Q δ}
  {p q r : Pin w} {i j m : J} {x y : I}
  {n e f : ℕ} {F : Scene g}

theorem price_gate (δ : ℝ) (n : ℕ) : price δ (5*n+5) = 5*price δ n + 262144*δ := by
  unfold price
  push_cast
  ring

theorem price_half (δ : ℝ) (n : ℕ) : price δ (6*n+6) = 6*price δ n + 262144*δ := by
  unfold price
  push_cast
  ring

namespace Tick

theorem width (h : Tick F p i x e)
    (a : q.1 = p.1) : Tick F q i x e := by
  rcases (show ∀ a b : K, a = b ∨ a = opp b by decide) q.2 p.2 with v|v
  · rwa [Prod.ext a v]
  · rw [show q = flip p from Prod.ext a v]
    exact Scene.Direction.flip h

theorem gate (h : Tick F p i x n) (s : Tick F q j (adj x i) n) (e : i ≠ j)
    (u : F.Keeps p i) (v : F.Keeps q j)
    (c : AtVec T (2048*δ) (g.u p * g.u q) (g.u q * g.u p)) :
    Tick F q j x (5*n+5) := by
  apply (Scene.Direction.gate h s e u v c).mono
  rw [price_gate]
  linarith only [price_base g.nonneg n,g.nonneg]

theorem half (h : Tick F p i x n) (s : Tick F q j x n) (e : apart i j m)
    (v : F.Keeps q j) (z : F.Keeps r m) (c : g.Branch p q r) :
    Tick F r m x (6*n+6) := by
  apply (Scene.Direction.partial h s e v z c).mono
  rw [price_half]
  linarith only [price_base g.nonneg n,g.nonneg]

end Tick
end
end MIPStar.Connes.Cross
