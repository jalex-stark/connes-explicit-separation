import Connes.GapFormal.FolioDirect

/-! costfree.tex. Restricted characters on the last row. -/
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

variable (S : Plane p)
variable {a b : V × V}

omit [Fintype V] [DecidableEq V] in
/-- Evaluate the character of a joint pullback along a plane (sec:freegame). -/
lemma along (k : V) (b : V × V) : p.twist.bit k (S.joint b) =
    (p.twist.bit (S.u k) b.1 ^^ p.twist.bit (S.w k) b.2) := by
  rw [p.symmetric,S.combined,p.symmetric b.1,p.symmetric b.2]

/-- The first bottom outcome matches the pulled-back first column (sec:freegame). -/
lemma pass31 (h : (bottom p S).measure.E a * (west p).measure.E b ≠ 0) :
    a.1 = S.joint b := by
  refine distinguish p fun k => ?_
  have w := (west p).both (S.u k) (S.w k) b
  rw [joinG] at w
  rw [along]
  exact same_sign (P:=(bottom p S).measure) (Q:=(west p).measure) (a:=a) (b:=b)
    h ((bottom p S).a.star k) ((bottom p S).fst k a) w

/-- The second bottom outcome matches the pulled-back second column (sec:freegame). -/
lemma pass32 (h : (bottom p S).measure.E a * (center p).measure.E b ≠ 0) :
    a.2 = S.joint b := by
  refine distinguish p fun k => ?_
  have w := (center p).both (S.u k) (S.w k) b
  rw [joinH] at w
  rw [along]
  exact same_sign (P:=(bottom p S).measure) (Q:=(center p).measure) (a:=a) (b:=b)
    h ((bottom p S).b.star k) ((bottom p S).snd k a) w

/-- The bottom sum includes the offset in its last-column agreement (sec:freegame). -/
lemma pass33 (h : (bottom p S).measure.E a * (east p).measure.E b ≠ 0) :
    Tile.fuse a = S.offset + S.joint b := by
  refine distinguish p fun k => ?_
  rw [Tile.fuse,p.twist.right,p.twist.right,along,p.symmetric k S.offset,S.offset_bit]
  have h₀ : ((bottom p S).a.M k * (bottom p S).b.M k)ᴴ =
      (bottom p S).a.M k * (bottom p S).b.M k := (bottom p S).joint.star (k,k)
  refine same_sign (P:=(bottom p S).measure) (Q:=(east p).measure) (a:=a) (b:=b)
    h h₀ ((bottom p S).both k k a) ?_
  rw [twist,Matrix.smul_mul,(east p).both,smul_smul]
  simp only [sgn_xor]

#print axioms pass31
#print axioms pass32
#print axioms pass33
end MIPStar.GapFormal.ScalePrice.Bell
