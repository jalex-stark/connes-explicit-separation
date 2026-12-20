import Connes.GapFormal.PadAux

/-! costfirst.tex sec:intermediate. A raw affine-line decoder for arbitrary strategies. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Wide
open Grove Grove.Bill Grove.Raw HS Wire Real Channel Leakage
variable {F E Z ι κ : Type} [Field F] [Fintype F] [Field E] [Fintype E]
  [Fintype Z] [AddCommGroup Z] [Module F Z]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
local notation "Pts" => (Draw.uniform (V F))
local notation "Lns" => (Draw.uniform (V F × V F))
local notation "Dirs" => (Draw.uniform (V F × F))
local notation "Par" => (Draw.uniform F)
local notation "All" => (Draw.uniform (Point E))

open Decoder
variable (v : ι × κ → ℂ) (M : Lines F → Projectors (Answer F) ι)
  (N : Lines F → Projectors (Answer F) κ)

/-- The two measurements work on every vector, including a subnormalized component
(sec:intermediate). -/
def Decodes :=
  ∃ (m : POVM (Outcome F) ι) (n : POVM (Outcome F) κ), ∀ v : ι × κ → ℂ,
    Enlarge.fail m n Option.isSome v ≤ 2*21^2*clash v M N ∧
    (1-4/1000)*√(active v M N m n) ≤ √(2*clash v M N) +
      4/1000*√(Enlarge.fail m n Option.isSome v)

namespace Chart
variable (c : Chart F E Z) [DecidableEq E]
include c in
/-- Construct both raw decoder measurements using a specified auxiliary chart (sec:intermediate). -/
theorem decode (q : Fintype.card F = 2^18) : Decodes M N := by
  obtain ⟨m⟩ := exists_player (scan c.geometry (c.instruments M)) c.labels
  obtain ⟨n⟩ := exists_player (scan c.geometry (c.instruments N)) c.labels
  refine ⟨m.measurement,n.measurement,fun v => ?_⟩
  have k := Raw.estimates v (c.instruments M) (c.instruments N) m n
    (c.review M q) (c.review N q) (c.scored M m q) (c.scored N n q)
  rw [c.actual_P] at k
  rw [actual_fail,c.actual_active]
  exact k
end Chart

/-- No pad cardinality, collision law, moment or operator estimate is assumed (sec:intermediate). -/
theorem decode (q : Fintype.card F = 2^18) : Decodes M N := by
  obtain ⟨K,f,r,h⟩ := auxiliary
  letI := f
  letI := r
  have k : Fintype.card K = (Fintype.card F)^18 := by
    rw [h,q,← pow_mul]
  obtain ⟨c⟩ := chart k
  exact c.decode M N q

#print axioms decode
end MIPStar.GapFormal.ScalePrice.Wide
