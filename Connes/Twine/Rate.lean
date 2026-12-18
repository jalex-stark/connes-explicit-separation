module

public import Connes.Twine.Cut

@[expose] public section
/-! Budget a gate using the two distinct directional costs. -/
namespace MIPStar.Connes.Twine

open Matrix ThomGame.Analysis Square Trit Clip MIPStar.Connes.Cross
noncomputable section
variable {d k w : ℕ} {T : Rect d k} {δ : ℝ} {Q : Clip.Bits w k}
  {g : Registers T Q δ} {p q : Pin w} {i j : J} {x : I} {F : Scene g} {m n : ℕ}

def toll (i : J) (m n : ℕ) := if i=2 then 2*m+n+3 else m+n+2

theorem toll_price (m n : ℕ) :
    price δ (toll i m n) = fee i (price δ m) + price δ n + 262144*δ := by
  unfold toll fee
  split
  · exact rate _ _
  · unfold price
    push_cast
    ring

theorem gate (h : Tick F p i x m) (t : Tick F q j (adj x i) n) (e : i ≠ j)
    (u : F.Keeps p i) (v : F.Keeps q j)
    (c : AtVec T (2048*δ) (g.u p * g.u q) (g.u q * g.u p)) :
    Tick F q j x (toll i m n) := by
  unfold Tick
  rw [toll_price]
  exact (ride h t e u v c).mono (by linarith only [g.nonneg])

theorem gate_at (h : Tick F p i x m) (t : Tick F q j (adj x i) n) (e : i ≠ j)
    (u : F.Keeps p i) (v : F.Keeps q j)
    (c : AtVec T (2048*δ) (g.u p * g.u q) (g.u q * g.u p))
    {l : ℕ} (r : toll i m n = l) : Tick F q j x l := r ▸ gate h t e u v c

theorem part_at {r : Pin w} {o : J}
    (h : Tick F p i x m) (t : Tick F q j x n)
    (e : apart i j o) (v : F.Keeps q j) (z : F.Keeps r o) (c : g.Branch p q r)
    {l : ℕ} (a : 2*m+n+3 = l) : Tick F r o x l := a ▸ branch h t e v z c

#print axioms gate

end
end MIPStar.Connes.Twine
