import Connes.GapFormal.GaitTests
import Connes.GapFormal.SquarePlay

/-! costfree.tex. Pairing two actions on field-valued words. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Bell
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open Incidence (Pairing Plane Design Label)
open Square (Action same_sign)
open Matrix Finset
open scoped MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F V : Type} [Field F] [CharP F 2] [AddCommGroup V] [Module F V]
    [Fintype V] [DecidableEq V] (p : Pairing F V)

/-- The direct-sum binary pairing (sec:freegame). -/
def pairing (p : Pairing F V) : Twist (V × V) where
  bit x y := p.twist.bit x.1 y.1 ^^ p.twist.bit x.2 y.2
  left w := ((show Parity fun x : (V × V) => p.twist.bit x.1 w.1 from
    fun x y => p.twist.left w.1 x.1 y.1).xor (show Parity fun x : (V × V) =>
      p.twist.bit x.2 w.2 from fun x y => p.twist.left w.2 x.2 y.2))
  right u := ((show Parity fun y : (V × V) => p.twist.bit u.1 y.1 from
    fun x y => p.twist.right u.1 x.1 y.1).xor (show Parity fun y : (V × V) =>
      p.twist.bit u.2 y.2 from fun x y => p.twist.right u.2 x.2 y.2))

omit [Fintype V] [DecidableEq V] in
/-- The two-register binary pairing separates its inputs (sec:freegame). -/
theorem pairing_inj (p : Pairing F V) : Function.Injective (pairing p).bit := by
  intro u v h
  apply Prod.ext
  · apply p.injective
    funext z
    simpa [pairing,p.twist.zero_right] using congrFun h (z,0)
  · apply p.injective
    funext z
    simpa [pairing,p.twist.zero_right] using congrFun h (0,z)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Two commuting lists define one prompt (sec:freegame). -/
structure Prompt (_p : Pairing F V) (ι : Type) [Fintype ι] [DecidableEq ι] where
  a : Action (V) ι
  b : Action (V) ι
  comm : ∀ u w, a.M u * b.M w = b.M w * a.M u

namespace Prompt
variable {p} (P : Prompt p ι)

/-- The action on all pairs of masks (sec:freegame). -/
def joint : Action (V × V) ι where
  M v := P.a.M v.1 * P.b.M v.2
  zero := by rw [Prod.fst_zero,Prod.snd_zero,P.a.zero,P.b.zero,Matrix.one_mul]
  add u v := by
    rw [Prod.fst_add,Prod.snd_add,P.a.add,P.b.add,Matrix.mul_assoc,
      ← Matrix.mul_assoc (P.a.M v.1),P.comm, Matrix.mul_assoc,Matrix.mul_assoc]
  star v := by rw [conjTranspose_mul,P.a.star,P.b.star,P.comm]

/-- Both outcomes of the prompt (sec:freegame). -/
def measure : Projectors (V × V) ι := P.joint.measure (pairing p) (pairing_inj p)

omit [DecidableEq V] in
/-- The first spectral value (sec:freegame). -/
theorem fst (u : V) (a : (V × V)) :
    P.a.M u * P.measure.E a = sgn (p.twist.bit u a.1) • P.measure.E a := by
  have h := P.joint.eigen (pairing p) (u,0) a
  change (P.a.M u * P.b.M 0) * P.measure.E a =
    sgn (p.twist.bit u a.1 ^^ p.twist.bit 0 a.2) • P.measure.E a at h
  simpa [P.b.zero,p.twist.zero_left] using h

omit [DecidableEq V] in
/-- The second spectral value (sec:freegame). -/
theorem snd (u : V) (a : (V × V)) :
    P.b.M u * P.measure.E a = sgn (p.twist.bit u a.2) • P.measure.E a := by
  have h := P.joint.eigen (pairing p) (0,u) a
  change (P.a.M 0 * P.b.M u) * P.measure.E a =
    sgn (p.twist.bit 0 a.1 ^^ p.twist.bit u a.2) • P.measure.E a at h
  simpa [P.a.zero,p.twist.zero_left] using h

omit [DecidableEq V] in
/-- Parity of two entries, with arbitrary masks (sec:freegame). -/
theorem both (u w : V) (a : (V × V)) :
    P.a.M u * P.b.M w * P.measure.E a =
      sgn (p.twist.bit u a.1 ^^ p.twist.bit w a.2) • P.measure.E a :=
  P.joint.eigen (pairing p) (u,w) a

end Prompt
#print axioms pairing_inj
#print axioms Prompt.fst
#print axioms Prompt.snd
#print axioms Prompt.both

end MIPStar.GapFormal.ScalePrice.Bell
