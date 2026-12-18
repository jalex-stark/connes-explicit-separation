module

public import Connes.BlockWing.Mixed

@[expose] public section
/-! A zero compression from two tagged measurements. No unconditional
mirror of the common tag is needed. -/
namespace MIPStar.Connes.BlockWing

open Matrix ThomGame.Analysis Square Trit Clip MIPStar.Connes.Cross Prism
noncomputable section
variable {d k w : ℕ} {T : Rect d k} {δ a : ℝ}
  {Q : Clip.Bits w k} {g : Registers T Q δ} {p q s : Pin w}
  {X Y : Obs d}

theorem control (g : Registers T Q δ)
    (h : Meet T X (Clip.read Q p) (Clip.read Q q) δ)
    (k : Square.Close (3*δ) (active Y*T) (T*Clip.read Q s))
    (c : Clash T (seen X 0) (seen X 1) (seen Y 0) (seen Y 1) δ)
    (u : Slide T a (g.u q) (g.u s) true) :
    Square.Close (2*a+8620*δ) (active X * L (g.u s) (active X*T)) 0 := by
  have x := port h (Clip.proj Q _) (Clip.proj Q _)
  have y := x.swap
  rw [← read_flip] at y
  have f := aligned g q x
  have b := aligned g (flip q) y
  have r : Slide T a (g.u (flip q)) (g.u s) true := by
    rw [Registers.flipped]
    exact slide_bits true false u
  have d₀ := diagonal f u (g.mirrored s)
  have d₁ := diagonal b r (g.mirrored s)
  have k' := key_act g s k
  have j₀ := middle b.toSlot f.proj (seen_proj Y 1) c.fj c.hg
  have j₁ := middle f.toSlot b.proj (seen_proj Y 0) c.gh c.jf
  have m₀ := mixed b.toSlot f.proj (X.ok.orth 0 1 (by decide)) (seen_sum Y 0) k' j₀
  have m₁ := mixed f.toSlot b.proj (X.ok.orth 1 0 (by decide)) (seen_sum Y 1) k' j₁
  have z := (d₀.add m₀).add (m₁.add d₁)
  rw [zero_add,zero_add,← Matrix.mul_add (seen X 0),← Matrix.mul_add (seen X 1),
    ← Matrix.add_mul (seen X 0) (seen X 1),← add_L,
    ← Matrix.add_mul (seen X 0) (seen X 1)] at z
  exact z.mono (by linarith)

#print axioms control
end
end MIPStar.Connes.BlockWing
