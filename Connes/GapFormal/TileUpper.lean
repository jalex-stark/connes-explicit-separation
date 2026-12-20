import Connes.GapFormal.TileRate

/-! costpacked.tex. Four ordinary cells in the square path. -/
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

/-- Disagreement event in the first row and second column (sec:packed). -/
def e12 := event v S.row1 S.col2
  (disagree (fun a => (L a).2) (fun b => (R b).1))

/-- Pay for the path step through the first row and second column (sec:packed). -/
lemma step12 :
    rms law.w (fun z => Board.term v (S.op12 (mask D P L R z))) ≤
      sqrt p₁ * sqrt (e12 L R S v) := by
  have h := ordinary D P v (fun i => (D.plane P i).u) (fun a => (L a).2)
    (fun b => (R b).1) S.row1 S.col2
  exact h

/-- Disagreement event in the first row and third column (sec:packed). -/
def e13 := event v S.row1 S.col3
  (disagree (fun a => fuse (L a)) (fun b => (R b).1))

/-- Pay for the path step through the first row and third column (sec:packed). -/
lemma step13 :
    rms law.w (fun z => Board.term v (S.op13 (mask D P L R z))) ≤
      sqrt p₁ * sqrt (e13 L R S v) := by
  have h := ordinary D P v (fun i => (D.plane P i).u) (fun a => fuse (L a))
    (fun b => (R b).1) S.row1 S.col3
  unfold term at h
  simp only [fuse,P.addL] at h
  exact h

/-- Disagreement event in the second row and third column (sec:packed). -/
def e23 := event v S.row2 S.col3
  (disagree (fun a => fuse (L a)) (fun b => (R b).2))

/-- Pay for the path step through the second row and third column (sec:packed). -/
lemma step23 :
    rms law.w (fun z => Board.term v (S.op23 (mask D P L R z))) ≤
      sqrt p₁ * sqrt (e23 L R S v) := by
  have h := ordinary D P v (fun i => (D.plane P i).w) (fun a => fuse (L a))
    (fun b => (R b).2) S.row2 S.col3
  unfold term at h
  simp only [fuse,P.addL] at h
  exact h

/-- Disagreement event in the second row and first column (sec:packed). -/
def e21 := event v S.row2 S.col1
  (disagree (fun a => (L a).1) (fun b => (R b).2))

/-- Pay for the path step through the second row and first column (sec:packed). -/
lemma step21 :
    rms law.w (fun z => Board.term v (S.op21 (mask D P L R z))) ≤
      sqrt p₁ * sqrt (e21 L R S v) := by
  have h := ordinary D P v (fun i => (D.plane P i).w) (fun a => (L a).1)
    (fun b => (R b).2) S.row2 S.col1
  exact h

#print axioms step12
#print axioms step13
#print axioms step23
#print axioms step21
end MIPStar.GapFormal.ScalePrice.Tile
