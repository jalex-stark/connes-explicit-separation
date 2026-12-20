import Connes.GapFormal.TileUpper

/-! costpacked.tex. The three bottom cells. -/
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
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype A] [Fintype B] (S : Board Label A B ι κ) (v : ι × κ → ℂ)
open BridgeJoin (event event_nn event_le)

open Real

/-- Mean bottom middle disagreement over visible labels (sec:packed). -/
def e32 := (U Label).E fun i => event v (S.row3 i) S.col2
  (disagree (fun a => (L a).2) (col D P R i))

/-- Bound the bottom middle sign change (sec:packed). -/
lemma step32 :
    rms law.w (fun z => Board.term v (S.op32 (t D z) (mask D P L R z))) ≤
      sqrt p₃ * sqrt (e32 D P L R S v) := by
  have h := bottom D P v (fun a => (L a).2) (col D P R) S.row3 S.col2
  simp only [Board.op32,show ∀ z, (mask D P L R z).h' = _ from
    fun z => funext (sign32 D P L R z)]
  exact h

/-- Mean bottom left disagreement over visible labels (sec:packed). -/
def e31 := (U Label).E fun i => event v (S.row3 i) S.col1
  (disagree (fun a => (L a).1) (col D P R i))

/-- Bound the bottom left sign change (sec:packed). -/
lemma step31 :
    rms law.w (fun z => Board.term v (S.op31 (t D z) (mask D P L R z))) ≤
      sqrt p₃ * sqrt (e31 D P L R S v) := by
  have h := bottom D P v (fun a => (L a).1) (col D P R) S.row3 S.col1
  simp only [Board.op31,show ∀ z, (mask D P L R z).g' = _ from
    fun z => funext (sign31 D P L R z)]
  exact h

/-- Mean bottom right disagreement with the plane offset (sec:packed). -/
def e33 := (U Label).E fun i => event v (S.row3 i) S.col3
  (disagree (fun a => fuse (L a)) (last D P R i))

/-- Bound the bottom right sign change (sec:packed). -/
lemma step33 :
    rms law.w (fun z => Board.term v (S.op33 (t D z) (mask D P L R z))) ≤
      sqrt p₃ * sqrt (e33 D P L R S v) := by
  have h := bottom D P v (fun a => fuse (L a)) (last D P R) S.row3 S.col3
  simp only [Board.op33,show ∀ z, (mask D P L R z).i' = _ from
    fun z => funext (sign33 D P L R z)]
  unfold term at h
  simp only [fuse,P.addL] at h
  exact h

#print axioms step32
#print axioms step31
#print axioms step33
end MIPStar.GapFormal.ScalePrice.Tile
