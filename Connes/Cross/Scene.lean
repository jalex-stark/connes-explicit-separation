module

public import Connes.Cross.Fixed
public import Connes.Cross.Triple

@[expose] public section
/-! The first row of the magic square determines four components.
The two right projectors used to select one component are multiplied
in order, without an assumption that they commute exactly. -/
namespace MIPStar.Connes.Cross

open Matrix ThomGame.Analysis Square Trit Clip
noncomputable section
variable {d k w : ℕ} {T : Rect d k} {δ a : ℝ}
  {Q : Clip.Bits w k} {g : Registers T Q δ}

def apart (i j k : J) := i ≠ j ∧ j ≠ k ∧ i ≠ k

instance (i j k : J) : Decidable (apart i j k) := by unfold apart; infer_instance

theorem apart.flip {i j k : J} (h : apart i j k) : apart j i k :=
  ⟨Ne.symm h.1,h.2.2,h.2.1⟩

theorem parity : ∀ i j k, apart i j k → ∀ x,
    Win.sign x k = (Win.sign x i ^^ Win.sign x j) := by decide

theorem bit_u (g : Registers T Q δ) (i : Fin w) (e : Bool) :
    g.u (i,Trit.bit e) = twist e (g.u (i,0)) := by
  cases e
  · rfl
  · exact g.flipped (i,0)

theorem signed_pair {i j k : Fin w} (b c : Bool)
    (e : AtVec T a (g.u (i,0) * g.u (j,0)) (g.u (k,0))) :
    AtVec T a (g.u (i,Trit.bit b) * g.u (j,Trit.bit c)) (g.u (k,Trit.bit (b ^^ c))) := by
  rw [bit_u,bit_u,bit_u,← twist_mul,← mul_twist,twist_xor]
  exact e.signed _

/-- A frame on three distinguished selector addresses. -/
structure Scene (g : Registers T Q δ) where
  addr : J → Fin w
  joined : ∀ i j k, apart i j k →
    AtVec T (8192*δ) (g.u (addr i,0) * g.u (addr j,0)) (g.u (addr k,0))
  near : Near T (read Q (addr 0,0)) (read Q (addr 1,0)) δ

namespace Scene

variable (F : Scene g)

def atPin (x : I) (j : J) : Pin w := (F.addr j,split j x)

def axis (x : I) (j : J) : U d := g.u (F.atPin x j)

def part (x : I) (Y : Rect d k) := Y * read Q (F.atPin x 0) * read Q (F.atPin x 1)

def corner (x : I) := F.part x T

theorem total : (F.corner 0 + F.corner 1) + (F.corner 2 + F.corner 3) = T := by
  let P := yes (Q (F.addr 0))
  let B := yes (Q (F.addr 1))
  change (T*P*B+T*P*(1-B)) + (T*(1-P)*B+T*(1-P)*(1-B)) = _
  rw [← Matrix.mul_add,← Matrix.mul_add,add_sub_cancel,Matrix.mul_one,Matrix.mul_one,
    ← Matrix.mul_add,add_sub_cancel,Matrix.mul_one]

variable {F} {X Y : Rect d k} {P R : U d} {x : I}

theorem restrict (F : Scene g) (x : I) (r : Square.Close a X Y) :
    Square.Close a (F.part x X) (F.part x Y) :=
  (r.rproj (Clip.proj Q _)).rproj (Clip.proj Q _)

theorem part_L (F : Scene g) (x : I) (P : U d) (X : Rect d k) :
    F.part x (L P X) = L P (F.part x X) := by
  rw [part,part,inner_mat,inner_mat]

theorem on_corner (F : Scene g) (x : I) (e : AtVec T a P R) :
    AtVec (F.corner x) a P R := by
  rw [AtVec,corner,← part_L,← part_L]
  exact F.restrict _ e

theorem pair (F : Scene g) (x : I) {i j k : J} (e : apart i j k) :
    AtVec T (8192*δ) (F.axis x i * F.axis x j) (F.axis x k) := by
  unfold axis atPin split
  rw [parity _ _ _ e]
  exact signed_pair _ _ (F.joined i j k e)

theorem commute (F : Scene g) (x : I) {i j k : J} (e : apart i j k) :
    AtVec T (16384*δ) (F.axis x i * F.axis x j) (F.axis x j * F.axis x i) := by
  exact ((F.pair x e).trans (F.pair x e.flip).symm).mono (by linarith)

theorem first_proj (g : Registers T Q δ) (p : Pin w) :
    Fixed (T * read Q p) (80*δ) (g.u p) := by
  have m := Square.Close.rproj (g.mirrored p) (Clip.proj Q p)
  have eq : R (Registers.v Q p) T * read Q p = T * read Q p := by
    rw [Registers.v,sign_R,Matrix.sub_mul,Matrix.add_mul,Matrix.mul_assoc,
      (Clip.proj Q p).isIdempotentElem.eq]
    abel
  rw [eq,← inner_mat] at m
  exact m

theorem eigen (F : Scene g) (x : I) (i : J) :
    Fixed (F.corner x) (9216*δ) (F.axis x i) := by
  have n := g.nonneg
  have s : Fixed (F.corner x) (80*δ) (F.axis x 0) :=
    (first_proj g (F.atPin x 0)).rproj (Clip.proj Q (F.atPin x 1))
  have t : Fixed (F.corner x) (108*δ+80*δ+108*δ) (F.axis x 1) := by
    have c : Near T (read Q (F.atPin x 0)) (read Q (F.atPin x 1)) δ :=
      ((F.near.change (y := F.atPin x 0) rfl).flip.change (y := F.atPin x 1) rfl).flip
    exact ((first_proj g (F.atPin x 1)).rproj (Clip.proj Q (F.atPin x 0))).move c
  fin_cases i
  · exact s.mono (by linarith)
  · exact t.mono (by linarith)
  · have h := F.on_corner x (F.pair x (show apart 0 1 2 by decide))
    exact ((s.mul t).replace h.symm).mono (by linarith)

end Scene
end
end MIPStar.Connes.Cross
