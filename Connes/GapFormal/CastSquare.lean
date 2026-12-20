import Connes.GapFormal.CastSides

/-! sec:packed. The seven square comparisons on padded answers. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.StagePlay
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open Incidence (Pairing Plane Design Label)
open Square (Action same_sign)
open Matrix Finset
open scoped MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
open Bell Sampler Tableau
open BridgeHybrid (group mismatch)

variable {F V Q I C : Type} [Field F] [Fintype F] [CharP F 2]
    [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V]
    [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    (G : Design F V) (p : Pairing F V) (L R : Plan F Q V) (f g : V → I → C)
variable {a b : Fine Q V} (m n : I)

/-- The two fine outcomes and old answers pass the chosen role test (sec:packed). -/
def OK (i : AKey) (j : BKey) (a b : Fine Q V) (m n : I) :=
  bad (face p L f) (face p R g) G p i j (a,m) (b,n) = false

/-- Equality makes the inequality indicator false (sec:packed). -/
lemma solid {D : Type} {x y : D} (e : x = y) :
    decide (x ≠ y) = false := decide_eq_false (not_not.mpr e)

/-- Overlapping first-cell outcomes agree on their common seed (sec:packed). -/
lemma seed (h : overlapAt G p L R .one .one a b) : a.1.1 = b.1.1 := by
  rw [overlapAt,row,column,sqr_eq,sqr_eq] at h
  exact pass11 p (a:=a.1) (b:=b.1) (omit_r (omit_l h))

omit [Fintype I] [Fintype C] in
/-- Verify the first row and second column comparison (sec:packed). -/
lemma cell12 (h : overlapAt G p L R .one .two a b) :
    OK G p L R f g .one .two a b m n := by
  rw [overlapAt,row,column,sqr_eq,sqr_eq] at h
  have w := Bell.pass12 p (a:=a.1) (b:=b.1) (omit_r (omit_l h))
  exact solid w

omit [Fintype I] [Fintype C] in
/-- Verify the bottom middle comparison (sec:packed). -/
lemma cell32 (i : Label) (h : overlapAt G p L R (.three i) .two a b) :
    OK G p L R f g (.three i) .two a b m n := by
  rw [overlapAt,row,column,sqr_eq,sqr_eq] at h
  have w := Bell.pass32 p (G.plane p i) (a:=a.1) (b:=b.1) (omit_r (omit_l h))
  exact solid w

omit [Fintype I] [Fintype C] in
/-- Verify the bottom left comparison (sec:packed). -/
lemma cell31 (i : Label) (h : overlapAt G p L R (.three i) .one a b) :
    OK G p L R f g (.three i) .one a b m n := by
  rw [overlapAt,row,column,sqr_eq,sqr_eq] at h
  have w := Bell.pass31 p (G.plane p i) (a:=a.1) (b:=b.1) (omit_r (omit_l h))
  exact solid w

omit [Fintype I] [Fintype C] in
/-- Verify the bottom right comparison including the offset (sec:packed). -/
lemma cell33 (i : Label) (h : overlapAt G p L R (.three i) (.three ()) a b) :
    OK G p L R f g (.three i) (.three ()) a b m n := by
  rw [overlapAt,row,column,sqr_eq,sqr_eq] at h
  have w := Bell.pass33 p (G.plane p i) (a:=a.1) (b:=b.1) (omit_r (omit_l h))
  exact solid w

omit [Fintype I] [Fintype C] in
/-- Verify the first row and last column comparison (sec:packed). -/
lemma cell13 (h : overlapAt G p L R .one (.three ()) a b) :
    OK G p L R f g .one (.three ()) a b m n := by
  rw [overlapAt,row,column,sqr_eq,sqr_eq] at h
  have w := Bell.pass13 p (a:=a.1) (b:=b.1) (omit_r (omit_l h))
  exact solid w

omit [Fintype I] [Fintype C] in
/-- Verify the second row and last column comparison (sec:packed). -/
lemma cell23 (h : overlapAt G p L R .two (.three ()) a b) :
    OK G p L R f g .two (.three ()) a b m n := by
  rw [overlapAt,row,column,sqr_eq,sqr_eq] at h
  have w := Bell.pass23 p (a:=a.1) (b:=b.1) (omit_r (omit_l h))
  exact solid w

omit [Fintype I] [Fintype C] in
/-- Verify the second row and first column comparison (sec:packed). -/
lemma cell21 (h : overlapAt G p L R .two .one a b) :
    OK G p L R f g .two .one a b m n := by
  rw [overlapAt,row,column,sqr_eq,sqr_eq] at h
  have w := Bell.pass21 p (a:=a.1) (b:=b.1) (omit_r (omit_l h))
  exact solid w

#print axioms seed
#print axioms cell12
#print axioms cell33
end MIPStar.GapFormal.ScalePrice.StagePlay
