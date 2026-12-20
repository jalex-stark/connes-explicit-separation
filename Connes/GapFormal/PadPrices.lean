import Connes.GapFormal.PadWeight

/-! costdirections.tex. Restore scalar prices exactly, discarding the unused symbols. -/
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

namespace Chart
variable (c : Chart F E Z)
local notation "Domain" => ((V F × Z) × (V F × Z))
variable [DecidableEq E] (Q : Lines F → Projectors (Answer F) ι)
local notation "S₁" => (scan c.geometry (c.instruments Q))
variable {X : Op ι} (p : 0 ≤ X) (g : tr X = 1)
local notation "μ" => (measured Q p g)

omit [Module F Z]
/-- Recover raw collision loss in the auxiliary geometry (sec:directions). -/
lemma raw_eq : rawLoss μ = 1-Flow.collision S₁ X := by
  unfold rawLoss Flow.collision Flow.readings
  congr 1
  rw [← c.proj_avg (fun x => (Dirs).E (pay μ x))]
  refine (All).cong fun x => ?_
  simp only [scan,geometry,Draw.map_E]
  refine (Dirs).cong fun d => ?_
  simp only [pay,Grove.Decode.mass,report_weight c Q p g x d]
  apply c.narrow (fun j => c.weight Q X x d j ^ 2)
  intro j h
  rw [report_zero c Q x d j h]
  norm_num

/-- The raw directional change equals the spread of the padded measurement (sec:directions). -/
lemma change_eq : change μ = Score.spread S₁ X := by
  unfold change Score.spread Flow.sumE
  rw [← c.proj_avg (fun x => (Dirs).E (price μ x))]
  refine (All).cong fun x => ?_
  have l : (S₁).lines x = (Dirs).map (c.prompt (c.proj x)) := rfl
  rw [l,Draw.map_E]
  refine (Dirs).cong fun d => ?_
  simp only [price,Grove.Decode.dist,report_weight c Q p g x d,point_weight c Q p g x]
  apply c.narrow (fun j => (c.weight Q X x d j - tr (((S₁).M x).E j*X))^2)
  intro j h
  rw [report_zero c Q x d j h,point_zero c Q x j h]
  norm_num

/-- The padded prediction trace gives the raw agreement (sec:directions). -/
lemma hit_eq (a : Label F) :
    hit μ a.val = tr (prediction S₁ c.labels a*X) := by
  rw [hit,← c.proj_avg,prediction,← m_right,mixed_trace]
  exact (All).cong fun x => c.point_weight Q p g x _

/-- The padded operator price covers the raw charged loss (sec:directions). -/
theorem charged : tariff μ ≤ Score.debit S₁ X := by
  rw [tariff,raw_eq c Q p g,change_eq c Q p g,Score.debit]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Score.spread_le S₁ p g) (by norm_num))

#print axioms charged
#print axioms hit_eq
end Chart
end MIPStar.GapFormal.ScalePrice.Wide
