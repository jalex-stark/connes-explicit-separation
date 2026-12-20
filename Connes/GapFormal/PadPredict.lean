import Connes.GapFormal.PadEvents

/-! costfirst.tex. The active comparison only reads supported labels. -/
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

namespace Chart
variable (c : Chart F E Z) [DecidableEq E]
  (m : Player (scan c.geometry (c.instruments M)) c.labels)
  (n : Player (scan c.geometry (c.instruments N)) c.labels)
local notation "S₁" => (scan c.geometry (c.instruments M))
local notation "S₂" => (scan c.geometry (c.instruments N))

omit [Module F Z]

/-- Identify one prediction event after removing the padding (sec:intermediate). -/
lemma actual_predict : predict v N m.measurement = badPred v m S₂ := by
  rw [predict,← c.proj_avg]
  conv_lhs => arg 2; ext x; rw [Draw.sum]
  rw [Draw.sum,badPred]
  refine sum_congr rfl fun a _ => ?_
  conv_rhs => rw [missLabel,prediction,← m_const (All) (1:Op κ),← m_sub,pair_mix_r]
  refine (All).cong fun x => ?_
  change _ = BridgeJoin.pair v (m.success a) (1 - mix (c.geometry.lines x).w
    (fun w => ((S₂).P x w).E (c.labels a x)))
  conv_rhs => rw [← m_const (c.geometry.lines x) (1:Op κ),← m_sub,pair_mix_r]
  have l : c.geometry.lines x = (Dirs).map (c.prompt (c.proj x)) := rfl
  change _ = (c.geometry.lines x).E (fun i => BridgeJoin.pair v (m.success a)
    (1-((S₂).P x i).E (c.labels a x)))
  rw [l,Draw.map_E]
  refine (Dirs).cong fun d => ?_
  rw [prompt,observed,wrong_scalar]
  simp only [labels,ne_eq,c.send.injective.eq_iff]
  rfl

/-- Both physical prediction events give the mean prediction error (sec:intermediate). -/
lemma actual_active : active v M N m.measurement n.measurement = err₂ v m n := by
  unfold active err₂
  rw [actual_predict,actual_predict]

#print axioms actual_predict
#print axioms actual_active
end Chart
end MIPStar.GapFormal.ScalePrice.Wide
