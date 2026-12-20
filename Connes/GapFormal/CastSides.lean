import Connes.GapFormal.CastPad

/-! sec:packed. One fine answer space and the honest first-stage measurements. -/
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

/-- Fine answer containing both square and auxiliary components (sec:packed). -/
abbrev Fine (Q V : Type) := (V × V) × Q × V
/-- Adjoin an old answer to the fine answer (sec:packed). -/
abbrev Answer (Q V I : Type) := Fine Q V × I

/-- Unused fields can be filled locally. The stored first character is also the seed in the data
prompt (sec:packed). -/
def face : Panel.Face Q V I C (Answer Q V I) (Answer Q V I) where
  scheme := Sampler.scheme L p
  ask := L.ask
  label a := a.1.2
  old a := a.2
  seed a := a.1.1.1
  answer a := a.2
  spin a := a.1.1.2
  twin a := a.1.2
  report := f

/-- Instantiate the packed free game with both adaptive samplers (sec:packed). -/
def free := Tableau.game (face p L f) (face p R g) G p

/-- Honest row measurement on the padded fine alphabet (sec:packed). -/
def row : AKey → Projectors (Fine Q V) (V × V)
  | .one => sqr (L.ask 0,0) (Bell.top p).measure
  | .two => sqr (L.ask 0,0) (Bell.middle p).measure
  | .three i => sqr (L.ask 0,0) (Bell.bottom p (G.plane p i)).measure
  | .ask => extn (0,0) (jointRead p L)
  | .mirror => extn (0,0) (jointRead p R)
  | .ref i => extn (0,0) (refRead p R i)

/-- Honest column measurement on the padded fine alphabet (sec:packed). -/
def column : BKey → Projectors (Fine Q V) (V × V)
  | .one => sqr (L.ask 0,0) (Bell.west p).measure
  | .two => sqr (L.ask 0,0) (Bell.center p).measure
  | .three _ => sqr (L.ask 0,0) (Bell.east p).measure
  | .ask => extn (0,0) (jointRead p R)
  | .mirror => extn (0,0) (jointRead p L)
  | .ref i => extn (0,0) (refRead p L i)

/-- Place both players' prompt measurements in one indexed family (sec:packed). -/
def list : AKey ⊕ BKey → Projectors (Fine Q V) (V × V) :=
  Sum.elim (row G p L R) (column p L R)

/-- Require a nonzero product of row and column outcome projectors (sec:packed). -/
def overlapAt (i : AKey) (j : BKey) (a b : Fine Q V) :=
  (row G p L R i).E a * (column p L R j).E b ≠ 0

#print axioms face
#print axioms free
#print axioms list
end MIPStar.GapFormal.ScalePrice.StagePlay
