import Connes.GapFormal.CodedSource

/-! Dinur/paper/costdirections.tex and costreuse.tex. Separate the
remaining local operator assertion from all record and grid data. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Codes
open Wire SumTest Curve Finset Module
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]

open Lists Signal
/-- Twelve slot parameters, a key law and the seven-bit compression maps (sec:directions). -/
structure Bundle (F : Type) where
  slots : Fin 12 ↪ F
  law : Draw BatchKey
  rational : FiniteOdds law
  hash : BatchKey → Fin 12 → F → Seven

namespace Bundle
variable [Fintype F] (b : Bundle F) (s : Fin 18 ↪ F)

/-- Combine the direction chart with the keyed affine batch design (sec:directions). -/
def geometry : Geometry F where
  lines := through (chart s)
  batches := bunch F b.law
  atSlot := member b.slots
  scalar := scalar s
  compress z := b.hash z.2.2

/-- Conditional line sampling has rational probabilities (sec:directions). -/
theorem rationalLines (z : Point F) : FiniteOdds ((b.geometry s).lines z) :=
  (FiniteOdds.uniform F).map _

/-- The batch draw has rational probabilities (sec:directions). -/
theorem rationalBatch : FiniteOdds (b.geometry s).batches :=
  ((FiniteOdds.uniform _).product b.rational).map _

/-- Recovery requirement for legal labels at all local instruments (sec:directions). -/
def Recovers [DecidableEq F] : Prop := (b.geometry s).Decodes ok (reading s)

end Bundle
#print axioms Bundle.geometry
#print axioms Bundle.rationalLines
#print axioms Bundle.rationalBatch
#print axioms Bundle.Recovers
end MIPStar.GapFormal.ScalePrice.Codes
