import Connes.GapFormal.EncodingAddresses

/-! costpacked.tex. Supply all assumptions of the cubic independent-address reduction. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Encoding
open Finset Circuit Feed
open First hiding Record
open First.Slot (Control Side Prompt)
open Tableau (Role AKey BKey)
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F K X Y L : Type} [Field F] {a : Bank F X} {b : Bank F Y}

open Lists (Row Rows Cell cells)
open Second (Point)
open SumTest (Record Cubic)
variable [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
    [Field K] [Fintype K] (w : Front F K)
variable (s : w.d = switches w.e)

open Signal (Draw)
open Connes.Dinur.BridgeJoin (reject)

/-- The actual record source for the two independent quadratic addresses (sec:packed). -/
def source [DecidableEq F] :
    Codes.Source (Second.X K) (Second.Y K) (Book F K) (Book F K) F where
  G := w.packed
  α := Draw.uniform _
  β := Draw.uniform _
  oddsX := FiniteOdds.uniform _
  oddsY := FiniteOdds.uniform _
  nz := w.total
  free := w.free
  gap := w.finite
  readX x := decode (alice w s x).input
  readY y := decode (bob w s y).input
  A x y := (rules w s x y).A
  B x y := (rules w s x y).B
  ca x y := (rules w s x y).ca
  cb x y := (rules w s x y).cb
  loss x y u v h j := by
    have k := (rules w s x y).check u v j
    unfold reject at h
    rw [k] at h
    contradiction
  perfect := mirrors w s

include w in
/-- The two address spaces and the record alphabet meet the size bounds (sec:packed). -/
lemma widths : Wire.Sizes (Second.X K) (Second.Y K) F :=
  ⟨(Second.sizeX w.h).le,(Second.sizeY w.h).le,w.G.q⟩

#print axioms source
#print axioms widths
end MIPStar.GapFormal.ScalePrice.Encoding
