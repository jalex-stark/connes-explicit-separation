import Deprecated.Connes.Phase3Wing.FareTwine
import Deprecated.Connes.Phase3Gap.Sheet

/-! In Twine the first basic generator is inverted. Obtain the cube
relation for the second generator from the two rows featuring sign
eight, then reverse the cyclic relations before taking the lifts. -/
namespace MIPStar.Connes.Phase3Wing.Backwards
open Square Crest Phase3Gap Cyclic
noncomputable section
variable {d k : ℕ} {η : ℝ} {Z : Rect d k} {X : Fin 20 → U d} {Y : Fin 20 → U k}
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def turn (X : Fin 20 → U d) (i : Fin 20) := if i = 0 then (X i)⁻¹ else X i

theorem turn_moves (m : ∀ i, Moves Z η 1 (X i) (Y i)) (i : Fin 20) :
    Moves Z η 1 (turn X i) (turn Y i) := by
  unfold turn
  split
  · exact (m i).inv
  · exact m i

theorem cube {a b : U d} {u v : U k}
    (ma : Moves Z η 1 a u) (mb : Moves Z η 1 b v) (p : 0 ≤ η)
    (e : Bound Z η 1 (b*b*a⁻¹) 1) (f : Bound Z η 2 (b*a*b*a) 1) :
    Bound Z η 48 (a*a*a) 1 := by
  have j := (e.strip ma).symm
  have k := (j.mul j ma).mul j ma
  have l := (((j.left b).right mb).mul j ma)
  rw [show b*(b*b)*b*(b*b) = b*b*(b*b)*(b*b) by group] at l
  exact ((k.trans l.symm).trans f).weaken (by decide) p

theorem basic (m : ∀ i, Moves Z (4096*η) 1 (X i) (Y i)) (p : 0 ≤ η)
    (h : FareTwine.Inputs (Bound Z η) X (-1)) :
    Basic (Bound Z (4096*η) 48) (turn X) := by
  constructor
  · exact AtVec.mono h.c3 (by push_cast; linarith only [p])
  · change Bound Z (4096*η) 48 (X 16*X 16*X 16*((X 0)⁻¹)⁻¹) 1
    rw [inv_inv]
    exact AtVec.mono h.c7 (by push_cast; linarith only [p])
  · exact AtVec.mono h.c8 (by push_cast; linarith only [p])
  · exact AtVec.mono h.c9 (by push_cast; linarith only [p])
  · apply cube (m 1) (m 8) (by positivity)
    · exact AtVec.mono h.c18 (by push_cast; linarith only [p])
    · exact AtVec.mono h.c10 (by push_cast; linarith only [p])

theorem reverse {a r z : U d} {b : U k}
    (m : Moves Z η 1 a b) (p : 0 ≤ η)
    (h : Core (Bound Z (64*η) 48) z a⁻¹ r (a⁻¹*a⁻¹*a⁻¹)) :
    Core (Bound Z (65*η) 48) z a r (a*a*a) := by
  have inc {x : U d} (h : Bound Z (64*η) 48 x 1) :
      Bound Z (65*η) 48 x 1 := AtVec.mono h (by push_cast; linarith only [p])
  have flip {u : U d} (e : Bound Z (64*η) 48 (u*a⁻¹*u⁻¹*(a⁻¹)⁻¹) 1) :
      Bound Z (65*η) 48 (u*a*u⁻¹*a⁻¹) 1 := by
    have t : Bound Z η 3072 (u*a⁻¹*u⁻¹*(a⁻¹)⁻¹) 1 :=
      AtVec.mono e (by push_cast; linarith)
    have w := t.flip.conjugate m
    rw [show a*(u*a⁻¹*u⁻¹*(a⁻¹)⁻¹)⁻¹*a⁻¹ = u*a*u⁻¹*a⁻¹ by group] at w
    exact AtVec.mono w (by push_cast; linarith only [p])
  refine ⟨flip h.lamp_a,inc h.lamp_r,flip h.rot,inc ?_⟩
  convert h.ord.flip using 1
  simp only [mul_inv_rev,inv_inv,mul_assoc]

theorem lift (m : ∀ i, Step (4096*η) Z Z (X i) (Y i)) (p : 0 ≤ η)
    (h : FareTwine.Inputs (Bound Z η) X (-1)) :
    TestCore (State Z) (2*(2*(65*(4096*η)))) (Lift (Twine.restore X)) := by
  have v := fun i => Crest.moves (m i)
  have w := Cyclic.both (turn_moves v) (basic v p h) (by positivity)
  have e := reverse (v 0) (by positivity) (z:=X 9) (r:=X 1) w.1
  have f := reverse (v 0) (by positivity) (z:=(X 9)⁻¹) (r:=X 1) w.2
  exact triple (by positivity) (double (by positivity) e f)

#print axioms lift
end
end MIPStar.Connes.Phase3Wing.Backwards
