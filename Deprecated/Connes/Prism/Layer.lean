import Connes.Prism.Layer
import Deprecated.Connes.Cross.Sound
import Deprecated.Connes.Prism.Polynomial

/-! Declarations formerly in `Connes.Prism.Layer` that no main theorem uses. -/

/-! A layer of supplied signs gives a complete system of registers
on the comparisons retained in that layer. -/
namespace MIPStar.Connes.Prism

open Matrix AltPort Square Trit Clip Cross
noncomputable section
variable {d k l w n t : ℕ} {δ η : ℝ} {T : Rect d k} {Q : Clip.Bits w k}
  {X : Fin l → Obs d} {s : Scheme l w} {f : Plan l w}

def Releases (s : Scheme l w) (f : Plan l w) (n t : ℕ) : Prop :=
  ∀ {d k : ℕ} {T : Rect d k} {Q : Clip.Bits w k} {δ : ℝ} (g : Registers T Q δ),
    Verified g (cut s f n) → ∀ y i j p q, f y = Lens.pair i j p q (n+1) →
    Slide T (8*price δ (budget t)) (g.u ((s i).key.1,0)) (g.u ((s j).key.1,0)) true

theorem released (v : valid s f = true) (e : Layer s f n T X Q δ)
    (c : Releases s f n t) {y : Fin w} {i j : Fin l} {p q : K}
    (a : f y = Lens.pair i j p q (n+1)) :
    Square.Close (radius t δ) (weight (active (X i)+active (X j))*T) T := by
  have b (u : Fin l) : (f (s u).key.1).stage ≤ n :=
    (valid.base v u).le.trans (Nat.zero_le _)
  obtain ⟨g,h⟩ := Layer.obtain_model v e _ (b i)
  have m := c g h _ _ _ _ _ a
  have z := anti_on_right (s i).key (s j).key
    (show 0 ≤ 8*price δ (budget t) by have := e.nonneg; unfold price; positivity) m
  simp only [Clip.read,standin,if_pos (b i),if_pos (b j)] at z
  have x := weight_transfer (active_proj (X i)) (active_proj (X j))
    (Clip.proj Q (s i).key) (Clip.proj Q (s j).key) (e.raw i).key (e.raw j).key
  refine (x.trans z).mono ?_
  have j := price_width δ t
  rw [width,show 27+t = t+22+5 by omega,pow_add _ _ 5] at j
  have u := price_base e.nonneg (budget t)
  unfold radius
  linarith only [j,u,e.nonneg]

end
end MIPStar.Connes.Prism
