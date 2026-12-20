import Connes.GapFormal.TileDraw

/-! costfree.tex. The two character words and the seven step signs. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Tile
open Signal (Draw)
open Incidence Incidence.Design
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
variable {F V A B : Type} [Field F] [Fintype F] [CharP F 2]
    [AddCommGroup V] [Module F V] [Fintype V]
local notation "U" => Draw.uniform

variable (D : Design F V) (P : Pairing F V)
variable (L : A → V × V) (R : B → V × V)

/-- Character word induced by a vector through the pairing (sec:freegame). -/
def code (x : V) : Character V := ⟨P.twist.bit x,P.twist.right x⟩

/-- Each role reads just two full field words, even on the merged prompts (sec:freegame). -/
def grid : Grid Label V V A B :=
  ⟨fun a => code P (L a).1,fun a => code P (L a).2,
    fun a => code P (L a).1,fun a => code P (L a).2,
    fun _ a => code P (L a).1,fun _ a => code P (L a).2,
    fun b => code P (R b).1,fun b => code P (R b).1,
    fun b => code P (R b).2,fun b => code P (R b).2,
    fun b => code P (R b).1,fun b => code P (R b).2⟩

/-- All comparison bits determined by one mask tape (sec:freegame). -/
def mask (z : Tape F V) : BridgePath.Mask A B :=
  (grid P L R).mask P.twist (left D P z) (right D P z)
    (fun a => P.twist.bit (L a).1 (s D z)) (fun a => P.twist.bit (L a).2 (s D z))

/-- Add the two vector components of an answer (sec:freegame). -/
def fuse (x : V × V) := x.1+x.2
/-- Pull a column answer back along the plane for one label (sec:freegame). -/
def col (i : Label) (b : B) := (D.plane P i).joint (R b)
/-- Add the plane offset to the pulled-back column answer (sec:freegame). -/
def last (i : Label) (b : B) := (D.plane P i).offset + col D P R i b

omit [Fintype V] in
/-- Express the bottom left sign by the pulled-back column (sec:freegame). -/
lemma sign31 (z : Tape F V) (b : B) :
    (mask D P L R z).g' b = P.twist.bit (col D P R (t D z) b) (s D z) := by
  unfold col
  conv_rhs => rw [show R b = ((R b).1,(R b).2) from rfl,(D.plane P _).combined]
  rfl

omit [Fintype V] in
/-- Express the bottom middle sign by the same pullback (sec:freegame). -/
lemma sign32 (z : Tape F V) (b : B) :
    (mask D P L R z).h' b = P.twist.bit (col D P R (t D z) b) (s D z) :=
  sign31 D P L R z b

/-- Express the bottom right sign using the offset (sec:freegame). -/
lemma sign33 (z : Tape F V) (b : B) :
    (mask D P L R z).i' b = P.twist.bit (last D P R (t D z) b) (s D z) := by
  rw [last,P.addL,(D.plane P _).offset_bit,← sign31 D P L R z b]
  rfl

#print axioms grid
#print axioms sign33
end MIPStar.GapFormal.ScalePrice.Tile
