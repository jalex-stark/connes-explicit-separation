import Connes.Phase3Wing.Micro
import Deprecated.Connes.Phase3Wing.Crossing
import Deprecated.Connes.Phase3Wing.Sector

/-! Transfer selected directions across a change of left mirrors.
Only the three addresses of the frame and the tested pin have to agree
on the right. The ordered cuts therefore pick the same rectangular
state for both frames. -/
namespace MIPStar.Connes.Phase3Wing.Foil
open Matrix AltPort Square Trit Clip Prism Cross Balance
noncomputable section
variable {d k w n m : ℕ} {δ ε α : ℝ} {T : Rect d k} {Q Q' : Clip.Bits w k}
  {g : Registers T Q δ} {z : Registers T Q' ε} {F : Scene g} {G : Scene z}
  {p : Pin w} {i : J} {x y : I}
set_option maxHeartbeats 1150000
set_option maxRecDepth 32768

theorem direction (d : ∀ j, Q (F.addr j) = Q' (G.addr j))
    (a : Q p.1 = Q' p.1) (h : F.Direction p x y α) :
    G.Direction p x y (α+240*(δ+ε)) := by
  have un (i : J) (x : I) :
      read Q (F.atPin x i) = read Q' (G.atPin x i) := by
    simp only [Clip.read,Scene.atPin,d]
  have st : F.corner x = G.corner x := by
    rw [Scene.corner,Scene.corner,Scene.part,Scene.part,un,un]
  have eq : Registers.v Q p = Registers.v Q' p := by
    apply Subtype.ext
    simp only [Registers.v,sign_val,Clip.read,a]
  have r := g.mirrored p
  rw [eq] at r
  have e : AtVec T (80*δ+80*ε) (g.u p) (z.u p) :=
    Square.Close.trans r (Square.Close.symm (z.mirrored p))
  intro j
  have t : Registers.v Q (F.atPin y j) = Registers.v Q' (G.atPin y j) := by
    apply Subtype.ext
    rw [Registers.v,Registers.v,sign_val,sign_val,un]
  have f := g.mirrored (F.atPin y j)
  rw [t] at f
  have v := f.comp r
  have u := (z.mirrored (G.atPin y j)).comp (z.mirrored p)
  have b : AtVec T ((80*ε+80*ε)+(80*δ+80*δ)) (G.axis y j * z.u p) (F.axis y j * g.u p) :=
    Square.Close.trans u (Square.Close.symm v)
  have w := F.on_corner x b
  rw [AtVec,Square.L_mul,Square.L_mul] at w
  rw [Cross.Fixed,← st]
  exact ((w.trans (h j)).trans (F.on_corner x e)).mono (by linarith only)

end
end MIPStar.Connes.Phase3Wing.Foil
