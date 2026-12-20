import Connes.GapFormal.Spectrum
import Connes.GapFormal.Data

/-! Dinur/paper/squaremeasure.tex. Pair the two register masks and
measure two commuting binary representations in a common basis. -/
noncomputable section
namespace MIPStar.GapFormal.Square
open MIPStar.Connes.Dinur Bridge BridgePath Affine Matrix
open scoped MatrixOrder
set_option maxHeartbeats 1200000

/-- The direct-sum binary pairing (sec:square). -/
def pairing (m : ℕ) : Twist (Pair m) where
  bit x y := (dot m).bit x.1 y.1 ^^ (dot m).bit x.2 y.2
  left w := ((show Parity fun x : Pair m => (dot m).bit x.1 w.1 from
    fun x y => (dot m).left w.1 x.1 y.1).xor (show Parity fun x : Pair m =>
      (dot m).bit x.2 w.2 from fun x y => (dot m).left w.2 x.2 y.2))
  right u := ((show Parity fun y : Pair m => (dot m).bit u.1 y.1 from
    fun x y => (dot m).right u.1 x.1 y.1).xor (show Parity fun y : Pair m =>
      (dot m).bit u.2 y.2 from fun x y => (dot m).right u.2 x.2 y.2))

/-- The two-register bit pairing separates masks (sec:square). -/
theorem pairing_inj (m : ℕ) : Function.Injective (pairing m).bit := by
  intro u v h
  apply Prod.ext
  · apply dot_inj m
    funext z
    simpa [pairing,(dot m).zero_right] using congrFun h (z,0)
  · apply dot_inj m
    funext z
    simpa [pairing,(dot m).zero_right] using congrFun h (0,z)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- Two commuting lists define one prompt (sec:square). -/
structure Prompt (m : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] where
  a : Action (Bits m) ι
  b : Action (Bits m) ι
  comm : ∀ u w, a.M u * b.M w = b.M w * a.M u

namespace Prompt
variable (P : Prompt m ι)

/-- The action on all pairs of masks (sec:square). -/
def joint : Action (Pair m) ι where
  M v := P.a.M v.1 * P.b.M v.2
  zero := by rw [Prod.fst_zero,Prod.snd_zero,P.a.zero,P.b.zero,Matrix.one_mul]
  add u v := by
    rw [Prod.fst_add,Prod.snd_add,P.a.add,P.b.add,Matrix.mul_assoc,
      ← Matrix.mul_assoc (P.a.M v.1),P.comm, Matrix.mul_assoc,Matrix.mul_assoc]
  star v := by rw [conjTranspose_mul,P.a.star,P.b.star,P.comm]

/-- Both outcomes of the prompt (sec:square). -/
def measure : Projectors (Pair m) ι := P.joint.measure (pairing m) (pairing_inj m)

/-- The first spectral value (sec:square). -/
theorem fst (u : Bits m) (a : Pair m) :
    P.a.M u * P.measure.E a = sgn ((dot m).bit u a.1) • P.measure.E a := by
  have h := P.joint.eigen (pairing m) (u,0) a
  change (P.a.M u * P.b.M 0) * P.measure.E a =
    sgn ((dot m).bit u a.1 ^^ (dot m).bit 0 a.2) • P.measure.E a at h
  simpa [P.b.zero,(dot m).zero_left] using h

/-- The second spectral value (sec:square). -/
theorem snd (u : Bits m) (a : Pair m) :
    P.b.M u * P.measure.E a = sgn ((dot m).bit u a.2) • P.measure.E a := by
  have h := P.joint.eigen (pairing m) (0,u) a
  change (P.a.M 0 * P.b.M u) * P.measure.E a =
    sgn ((dot m).bit 0 a.1 ^^ (dot m).bit u a.2) • P.measure.E a at h
  simpa [P.a.zero,(dot m).zero_left] using h

/-- Parity of two entries, with arbitrary masks (sec:square). -/
theorem both (u w : Bits m) (a : Pair m) :
    P.a.M u * P.b.M w * P.measure.E a =
      sgn ((dot m).bit u a.1 ^^ (dot m).bit w a.2) • P.measure.E a :=
  P.joint.eigen (pairing m) (u,w) a

end Prompt
#print axioms pairing_inj
#print axioms Prompt.fst
#print axioms Prompt.snd
#print axioms Prompt.both
end MIPStar.GapFormal.Square
