import Connes.GapFormal.CastSquare

/-! sec:packed. Joint, mirror, reference, and full-block cells. -/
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

/-- Equal readouts have no mismatch (sec:packed). -/
lemma match_eq {D : Type} [DecidableEq D] {c d : D} (e : c = d) : mismatch c d = false :=
  decide_eq_false (not_not.mpr e)

omit [Fintype I] [Fintype C] in
/-- Verify Alice's joint question against Bob's mirror (sec:packed). -/
lemma mirrorA (h : overlapAt G p L R .ask .mirror a b) :
    OK G p L R f g .ask .mirror a b m n := by
  rw [overlapAt,row,column,extn_eq,extn_eq] at h
  have t : a.2 = b.2 := by
    by_contra e
    exact omit_r (omit_l h) (proj_orthogonal _ _ _ e)
  exact match_eq t

omit [Fintype I] [Fintype C] in
/-- Verify Bob's joint question against Alice's mirror (sec:packed). -/
lemma mirrorB (h : overlapAt G p L R .mirror .ask a b) :
    OK G p L R f g .mirror .ask a b m n := by
  rw [overlapAt,row,column,extn_eq,extn_eq] at h
  have t : a.2 = b.2 := by
    by_contra e
    exact omit_r (omit_l h) (proj_orthogonal _ _ _ e)
  exact match_eq t.symm

omit [Fintype I] [Fintype C] in
/-- Verify Alice's restricted reading against Bob's reference (sec:packed). -/
lemma refA (i : Fin 3) (h : overlapAt G p L R .ask (.ref i) a b) :
    OK G p L R f g .ask (.ref i) a b m n := by
  rw [overlapAt,row,column,extn_eq,extn_eq] at h
  exact match_eq (Bell.picked p L (a:=a.2) (b:=b.2) i (omit_r (omit_l h)))

omit [Fintype I] [Fintype C] in
/-- Verify Bob's restricted reading against Alice's reference (sec:packed). -/
lemma refB (i : Fin 3) (h : overlapAt G p L R (.ref i) .ask a b) :
    OK G p L R f g (.ref i) .ask a b m n := by
  rw [overlapAt,row,column,extn_eq,extn_eq] at h
  have q := reflected (M:=refRead p R i) (N:=jointRead p R) (a:=a.2) (b:=b.2)
    (omit_r (omit_l h))
  exact match_eq (Bell.picked p R (a:=b.2) (b:=a.2) i q)

omit [Fintype I] [Fintype C] in
/-- Verify Alice's full block against Bob's reference (sec:packed). -/
lemma blockA (u : Blocks L) (i : Fin 3) (h : overlapAt G p L R .two (.ref i) a b) :
    OK G p L R f g .two (.ref i) a b m n := by
  rw [overlapAt,row,column,sqr_eq,extn_eq] at h
  exact match_eq (Bell.full p L u (a:=a.1) (b:=b.2) i (M:=(Bell.middle p).measure)
    (omit_r (omit_l h)) (fun k => (Bell.middle p).snd k a.1))

omit [Fintype I] [Fintype C] in
/-- Verify Bob's full block against Alice's reference (sec:packed). -/
lemma blockB (u : Blocks R) (i : Fin 3) (h : overlapAt G p L R (.ref i) .two a b) :
    OK G p L R f g (.ref i) .two a b m n := by
  rw [overlapAt,row,column,extn_eq,sqr_eq] at h
  have q := reflected (M:=refRead p R i) (N:=(Bell.center p).measure) (a:=a.2) (b:=b.1)
    (omit_r (omit_l h))
  exact match_eq (Bell.full p R u (a:=b.1) (b:=a.2) i (M:=(Bell.center p).measure)
    q (fun k => (Bell.center p).snd k b.1))

#print axioms mirrorA
#print axioms mirrorB
#print axioms refA
#print axioms refB
#print axioms blockA
#print axioms blockB
end MIPStar.GapFormal.ScalePrice.StagePlay
