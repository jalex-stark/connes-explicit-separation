import Connes.Cross.Scene

/-! A direction records the corner reached by one binary sign.
Transport uses a contraction on the right. -/
namespace MIPStar.Connes.Cross

open Matrix AltPort Square Trit Clip
noncomputable section
variable {d k w : ℕ} {T : Rect d k} {δ a b : ℝ}
  {Q : Clip.Bits w k} {g : Registers T Q δ}

namespace Scene

variable (F : Scene g)

/-- Entry on source x, exit on target y. -/
def Direction (p : Pin w) (x y : I) (a : ℝ) : Prop :=
  ∀ i, Fixed (L (g.u p) (F.corner x)) a (F.axis y i)

/-- The pin commutes with the indicated selector. -/
def Keeps (p : Pin w) (i : J) :=
  Slide T (2048*δ) (g.u (F.addr i,0)) (g.u p) false

variable {F} {p q : Pin w} {x y z : I} {i j : J}

theorem Direction.mono (t : F.Direction p x y a) (h : a ≤ b) :
    F.Direction p x y b := fun i => (t i).mono h

theorem Keeps.all (h : F.Keeps p i) (x : I) :
    AtVec T (2048*δ) (F.axis x i * g.u p) (g.u p * F.axis x i) := by
  rw [axis,atPin,split,bit_u,← twist_mul,← mul_twist]
  exact AtVec.signed h _

theorem after (F : Scene g) (x : I) (p : Pin w) {P R : U d} (t : AtVec T a P R) :
    AtVec (L (g.u p) (F.corner x)) (a+2*(80*δ)) P R := by
  have h := F.on_corner x (t.right (g.mirrored p))
  rwa [AtVec,L_mul,L_mul] at h

theorem from_two (e : i ≠ j)
    (u : Fixed (L (g.u p) (F.corner x)) a (F.axis y i))
    (v : Fixed (L (g.u p) (F.corner x)) b (F.axis y j)) :
    F.Direction p x y (a+b+8448*δ) := by
  have ap := (rectHSNorm_nonneg _ _).trans u
  have bp := (rectHSNorm_nonneg _ _).trans v
  have n := g.nonneg
  intro r
  by_cases er : i = r
  · subst r
    exact u.mono (by linarith)
  by_cases fr : j = r
  · subst r
    exact v.mono (by linarith)
  have t := F.after x p (F.pair y (show apart i j r from ⟨e,fr,er⟩))
  exact ((u.mul v).replace t.symm).mono (by linarith)

theorem Keeps.local_eigen (h : F.Keeps p i) (x : I) :
    Fixed (L (g.u p) (F.corner x)) (2048*δ+9216*δ) (F.axis x i) :=
  (F.eigen x i).through (F.on_corner x (h.all x))

/-- The right correction for an oriented input. -/
def route (F : Scene g) (p : Pin w) (x : I) (Y : Rect d k) :=
  F.part x (R (Registers.v Q p) Y)

theorem route_norm (F : Scene g) (p : Pin w) (x : I) {X Y : Rect d k}
    (r : Square.Close a X Y) : Square.Close a (F.route p x X) (F.route p x Y) :=
  F.restrict _ (r.R _)

theorem route_L (F : Scene g) (p : Pin w) (x : I) (u : U d) (Y : Rect d k) :
    F.route p x (L u Y) = L u (F.route p x Y) := by
  rw [route,route,← LR,part_L]

theorem route_M (F : Scene g) (p : Pin w) (x : I) (P : M d) (X : Rect d k) :
    F.route p x (P*X) = P * F.route p x X := by
  simp only [route,part,R,Matrix.mul_assoc]

theorem route_start (F : Scene g) (x : I) (p : Pin w) :
    Square.Close (80*δ) (L (g.u p) (F.corner x)) (F.route p x T) := by
  rw [corner,route,← part_L]
  have h := g.mirrored p
  unfold Step at h
  exact F.restrict x h

theorem route_finish (F : Scene g) (p : Pin w) (x y : I) :
    Square.Close (40*δ+40*δ)
      (g.left (F.atPin y 0) * (g.left (F.atPin y 1) * F.route p x T))
      (F.route p x (F.corner y)) := by
  rw [← route_M,← route_M,corner,part]
  apply F.route_norm
  exact active_product (g.left_proj (F.atPin y 0)) (Clip.proj Q (F.atPin y 1))
    (g.agree (F.atPin y 1)) (g.agree (F.atPin y 0))

end Scene
end
end MIPStar.Connes.Cross
