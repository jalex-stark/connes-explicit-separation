import Connes.GapFormal.HarmonicSeparate

/-! costblock.tex eq:blockloss averaged over the hidden point and direction. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 600000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Harmonic
open Fee Bill Flow BridgeLift Ramp
open scoped Matrix.Norms.L2Operator

open Block
variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y) (Q : Scheme)

variable {H E D : Op ι} (h : 0 ≤ H) (e : Orth E) (d : Orth D)

variable (P R : Projectors F ι)

variable [Field F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))


/-- Average the integrated loss over the sampled prompts (eq:blockloss). -/
def average := Flow.readings S (fun P => charge Q h P S)

/-- The averaged defect price equals the trace of the leakage operator (eq:blockloss). -/
lemma spill_eq (H : Op ι) :
    Flow.readings S (fun P => spill P S H) = tr (leaked S * H^2) := by
  simp only [Flow.readings,spill,leaked,← m_right,mixed_trace,Finset.sum_mul,tr_sum]
  exact (Pts).cong fun x => Draw.flip _ _ _

/-- Bound the whole and separate mean efforts by the same integrated loss (eq:blockloss). -/
theorem mean_prices (k : Book Q h S) :
    2*whole S H ≤ average Q h S ∧
      2*pieces S H ≤ average Q h S + tr (leaked S * H^2) := by
  have e := (Pts).mono fun x =>
    (S.lines x).mono fun l => whole_price Q h (S.P x l) S (k.rule x l)
  have f := (Pts).mono fun x =>
    (S.lines x).mono fun l => piece_price Q h (S.P x l) S (k.rule x l)
  simp only [Draw.scale,Draw.add] at e f
  rw [← spill_eq]
  exact ⟨e,f⟩

#print axioms mean_prices
end Harmonic
end Grove
end MIPStar.GapFormal.ScalePrice
