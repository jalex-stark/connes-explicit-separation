import Connes.GapFormal.FolioLists

/-! costfree.tex. The shared operators and the sign at cell 33. -/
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

/-- Multiply the two first-row characters to obtain the third-column character (sec:freegame). -/
lemma joinZ (u : V) : (top p).a.M u * (top p).b.M u = (east p).a.M u := by
  change weyl p (u,0) 0 * weyl p (0,u) 0 = weyl p (u,u) 0
  rw [weyl_mul,(pairing p).zero_right]
  simp [sgn]

/-- Multiply the two second-row characters to obtain the other third-column character
(sec:freegame). -/
lemma joinX (w : V) : (middle p).a.M w * (middle p).b.M w = (east p).b.M w := by
  change weyl p 0 (0,w) * weyl p 0 (w,0) = weyl p 0 (w,w)
  rw [weyl_mul,(pairing p).zero_left]
  simp [sgn]

variable (S : Plane p) (v : V)

/-- Combine the first column characters on the selected plane (sec:freegame). -/
lemma joinG : (west p).a.M (S.u v) *
    (west p).b.M (S.w v) = (bottom p S).a.M v := by
  let u := S.u v
  let w := S.w v
  change weyl p (u,0) 0 * weyl p 0 (0,w) = weyl p (u,0) (0,w)
  rw [weyl_mul,(pairing p).zero_left]
  simp [sgn]

/-- Combine the second column characters on the selected plane (sec:freegame). -/
lemma joinH : (center p).a.M (S.u v) *
    (center p).b.M (S.w v) = (bottom p S).b.M v := by
  let u := S.u v
  let w := S.w v
  change weyl p (0,u) 0 * weyl p 0 (w,0) = weyl p (0,u) (w,0)
  rw [weyl_mul,(pairing p).zero_left]
  simp [sgn]

/-- The sign in cell 33 is exactly the crossing of X₂(w) and Z₂(u) (sec:freegame). -/
theorem twist : (bottom p S).a.M v * (bottom p S).b.M v =
    sgn (p.twist.bit (S.u v) (S.w v)) •
      ((east p).a.M (S.u v) *
        (east p).b.M (S.w v)) := by
  let u := S.u v
  let w := S.w v
  change weyl p (u,0) (0,w) * weyl p (0,u) (w,0) =
    sgn (p.twist.bit u w) • (weyl p (u,u) 0 * weyl p 0 (w,w))
  rw [weyl_mul,weyl_mul,(pairing p).zero_left]
  have hs : (pairing p).bit (0,u) (0,w) = p.twist.bit u w := by
    change (p.twist.bit 0 0 ^^ _) = _
    rw [p.twist.zero_left,Bool.false_xor]
  rw [hs, show sgn false = 1 from rfl,one_smul]
  simp

#print axioms joinZ
#print axioms joinX
#print axioms joinG
#print axioms joinH
#print axioms twist
end MIPStar.GapFormal.ScalePrice.Bell
