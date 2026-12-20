import Connes.GapFormal.DecodeMeasure

/-! costdirections.tex. Read the classical collision loss back in the original chart. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 620000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]

namespace Decode
open Curve Bill

variable [Field F]
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)

open Codes
variable [DecidableEq ι] [DecidableEq F] (s : Fin 18 ↪ F)
  (b : Bundle F) (M : Instruments F ι) {X : Op ι} (p : 0 ≤ X) (g : tr X = 1)
local notation "S₁" => (scan (b.geometry s) M)


omit [DecidableEq F] in
/-- Reindex a uniform point average by the chart (sec:directions). -/
lemma chart_avg (f : Point F → ℝ) : (Pts).E f = (Pts).E (fun x => f (chart s x)) :=
  (uniform_equiv (chart s).toEquiv f).symm

/-- Identify raw report loss with one minus operator collision (sec:directions). -/
lemma raw_eq :
    rawLoss (measured M p g) = 1-Flow.collision S₁ X := by
  rw [rawLoss,chart_avg s]
  apply congrArg (fun z => 1-z)
  refine (Pts).cong fun x => ?_
  have l : (S₁).lines x = (Par).map (name (chart s x)) := rfl
  rw [l,Draw.map_E]
  refine (Par).cong fun u => ?_
  simp only [pay,mass,report_weight s b M p g,Flow.letter]

/-- Identify directional change with the spread of the measurement (sec:directions). -/
lemma change_eq :
    change (measured M p g) = Score.spread S₁ X := by
  rw [change,chart_avg s]
  refine (Pts).cong fun x => ?_
  have l : (S₁).lines x = (Par).map (name (chart s x)) := rfl
  rw [l,Draw.map_E]
  refine (Par).cong fun u => ?_
  simp only [price,dist,report_weight s b M p g,point_weight s b M p g]

/-- Evaluate prediction mass as a trace pairing (sec:directions). -/
lemma hit_eq (k : Label F) :
    hit (measured M p g) k.val = tr (prediction S₁ (report s) k*X) := by
  rw [hit,chart_avg s,prediction,← m_right,mixed_trace]
  exact (Pts).cong fun x => point_weight s b M p g x _

/-- The operator price covers the classical charged loss (sec:directions). -/
theorem charged : tariff (measured M p g) ≤ Score.debit S₁ X := by
  rw [tariff,raw_eq s b M p g,change_eq s b M p g,Score.debit]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Score.spread_le S₁ p g) (by norm_num))

#print axioms charged
#print axioms hit_eq
end Decode
end Grove
end MIPStar.GapFormal.ScalePrice
