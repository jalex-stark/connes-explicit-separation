module

public import Connes.Cross.Magic

@[expose] public section
/-! Propagation budgets. Single-input steps add one unit while the two
branches have separate multiplicative costs. -/
namespace MIPStar.Connes.Cross

open Matrix ThomGame.Analysis Square Trit Clip
noncomputable section
variable {d k w l : ℕ} {T : Rect d k} {δ : ℝ}
  {Q : Clip.Bits w k} {g : Registers T Q δ}
  {p q r : Pin w} {i j m : J} {x y : I}
  {n e f : ℕ} {F : Scene g}

def price (δ : ℝ) (n : ℕ) := ((n:ℝ)+1)*(262144*δ)

theorem price_step (δ : ℝ) (n : ℕ) : price δ (n+1) = price δ n + 262144*δ := by
  simp only [price,Nat.cast_add,Nat.cast_one]
  ring

theorem price_gate (δ : ℝ) (n : ℕ) : price δ (5*n+5) = 5*price δ n + 262144*δ := by
  unfold price
  push_cast
  ring

theorem price_half (δ : ℝ) (n : ℕ) : price δ (6*n+6) = 6*price δ n + 262144*δ := by
  unfold price
  push_cast
  ring

theorem price_mono (h : 0 ≤ δ) (ef : e ≤ f) : price δ e ≤ price δ f :=
  mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.mpr ef) le_rfl) (by positivity)

theorem price_base (h : 0 ≤ δ) (n : ℕ) : 262144*δ ≤ price δ n := by
  simpa only [price,Nat.cast_zero,zero_add,one_mul] using price_mono h (Nat.zero_le n)

def Tick (F : Scene g) (p : Pin w) (i : J) (x : I) (n : ℕ) :=
  F.Direction p x (adj x i) (price δ n)

namespace Tick

theorem raise (h : Tick F p i x e) (t : e ≤ f) : Tick F p i x f :=
  Scene.Direction.mono h (price_mono g.nonneg t)

theorem width (h : Tick F p i x e)
    (a : q.1 = p.1) : Tick F q i x e := by
  rcases (show ∀ a b : K, a = b ∨ a = opp b by decide) q.2 p.2 with v|v
  · rwa [Prod.ext a v]
  · rw [show q = flip p from Prod.ext a v]
    exact Scene.Direction.flip h

theorem begin_at (h : F.Keeps p i) (t : Slide T (131072*δ) (g.u (F.addr j,0)) (g.u p) true)
    (e : i ≠ j) (x : I) : Tick F p i x 0 :=
  (Scene.start h t e x).mono (by linarith only [price_base g.nonneg 0,g.nonneg])

theorem side (h : Tick F p i x n) (t : g.Branch (F.atPin x i) p q) :
    Tick F q i x (n+1) := by
  apply (Scene.Direction.side h t).mono
  rw [price_step]
  linarith only [price_base g.nonneg n,g.nonneg]

theorem gate (h : Tick F p i x n) (s : Tick F q j (adj x i) n) (e : i ≠ j)
    (u : F.Keeps p i) (v : F.Keeps q j)
    (c : AtVec T (2048*δ) (g.u p * g.u q) (g.u q * g.u p)) :
    Tick F q j x (5*n+5) := by
  apply (Scene.Direction.gate h s e u v c).mono
  rw [price_gate]
  linarith only [price_base g.nonneg n,g.nonneg]

theorem full (h : Tick F p i x n) (e : apart i j m) (v : F.Keeps q j)
    (z : F.Keeps r m) (c : AtVec T (8192*δ) (g.u r * g.u p) (g.u q)) :
    Tick F q j x (n+1) := by
  apply (Scene.Direction.full h e v z c).mono
  rw [price_step]
  linarith only [price_base g.nonneg n,g.nonneg]

theorem half (h : Tick F p i x n) (s : Tick F q j x n) (e : apart i j m)
    (v : F.Keeps q j) (z : F.Keeps r m) (c : g.Branch p q r) :
    Tick F r m x (6*n+6) := by
  apply (Scene.Direction.partial h s e v z c).mono
  rw [price_half]
  linarith only [price_base g.nonneg n,g.nonneg]

theorem anti (e : i ≠ j) (a : Tick F p i 0 n) (b : Tick F p i 1 n)
    (c : Tick F p i 2 n) (d : Tick F p i 3 n) :
    Slide T (8*price δ n) (g.u (F.addr j,0)) (g.u p) true := by
  have h : ∀ x, F.Direction p x (adj x i) (price δ n) := by
    intro x
    fin_cases x
    · exact a
    · exact b
    · exact c
    · exact d
  exact (Scene.collect h e).mono (by linarith only [price_base g.nonneg n,g.nonneg])

end Tick
end
end MIPStar.Connes.Cross
