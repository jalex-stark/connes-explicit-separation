import Connes.GapFormal.FolioTwist

/-! costfree.tex. Agreements on the first two rows. -/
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

omit [Fintype V] [DecidableEq V] in
/-- Equality of all binary characters distinguishes the vector labels (sec:freegame). -/
lemma distinguish {a b : V} (h : ∀ k, p.twist.bit k a = p.twist.bit k b) : a = b := by
  apply p.injective
  funext k
  rw [p.symmetric a k,p.symmetric b k,h]

variable {a b : V × V}

/-- Overlapping outcomes agree in the first row and first column (sec:freegame). -/
lemma pass11 (h : ((top p).measure.E a) * ((west p).measure.E b) ≠ 0) :
    a.1 = b.1 := by
  refine distinguish p fun k => ?_
  exact same_sign (P:=(top p).measure) (Q:=(west p).measure) (a:=a) (b:=b)
    h ((west p).a.star k) ((top p).fst k a) ((west p).fst k b)

/-- Overlapping outcomes agree in the first row and second column (sec:freegame). -/
lemma pass12 (h : ((top p).measure.E a) * ((center p).measure.E b) ≠ 0) :
    a.2 = b.1 := by
  refine distinguish p fun k => ?_
  exact same_sign (P:=(top p).measure) (Q:=(center p).measure) (a:=a) (b:=b)
    h ((center p).a.star k) ((top p).snd k a) ((center p).fst k b)

/-- Overlapping outcomes agree in the second row and first column (sec:freegame). -/
lemma pass21 (h : ((middle p).measure.E a) * ((west p).measure.E b) ≠ 0) :
    a.1 = b.2 := by
  refine distinguish p fun k => ?_
  exact same_sign (P:=(middle p).measure) (Q:=(west p).measure) (a:=a) (b:=b)
    h ((west p).b.star k) ((middle p).fst k a) ((west p).snd k b)

/-- Overlapping outcomes agree in the second row and second column (sec:freegame). -/
lemma pass22 (h : ((middle p).measure.E a) * ((center p).measure.E b) ≠ 0) :
    a.2 = b.2 := by
  refine distinguish p fun k => ?_
  exact same_sign (P:=(middle p).measure) (Q:=(center p).measure) (a:=a) (b:=b)
    h ((center p).b.star k) ((middle p).snd k a) ((center p).snd k b)

/-- The first row sum matches the first component of the last column (sec:freegame). -/
lemma pass13 (h : ((top p).measure.E a) * ((east p).measure.E b) ≠ 0) :
    Tile.fuse a = b.1 := by
  refine distinguish p fun k => ?_
  have hl := (top p).both k k a
  rw [joinZ] at hl
  rw [Tile.fuse,p.twist.right]
  exact same_sign (P:=(top p).measure) (Q:=(east p).measure) (a:=a) (b:=b)
    h ((east p).a.star k) hl ((east p).fst k b)

/-- The second row sum matches the second component of the last column (sec:freegame). -/
lemma pass23 (h : ((middle p).measure.E a) * ((east p).measure.E b) ≠ 0) :
    Tile.fuse a = b.2 := by
  refine distinguish p fun k => ?_
  have hl := (middle p).both k k a
  rw [joinX] at hl
  rw [Tile.fuse,p.twist.right]
  exact same_sign (P:=(middle p).measure) (Q:=(east p).measure) (a:=a) (b:=b)
    h ((east p).b.star k) hl ((east p).snd k b)

#print axioms pass11
#print axioms pass12
#print axioms pass13
#print axioms pass21
#print axioms pass22
#print axioms pass23
end MIPStar.GapFormal.ScalePrice.Bell
