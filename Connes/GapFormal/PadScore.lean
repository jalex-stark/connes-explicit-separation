import Connes.GapFormal.PadPrices

/-! costdirections.tex and costfirst.tex. The raw score for any player. -/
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

variable (m : Player (scan c.geometry (c.instruments Q)) c.labels)

omit [Module F Z] in
/-- Prove the score inequality for a padded decoder using the raw recovery theorem
(sec:directions). -/
theorem scored (q : Fintype.card F = 2^18) : ScoreBound m := by
  intro X p g
  change fee ≤ Score.debit S₁ X + _
  have v := mul_pos θ_pos Score.k_pos
  rcases le_total fee (Score.debit S₁ X) with e|e
  · exact e.trans (le_add_of_nonneg_right
      (mul_nonneg v.le (positive_pair (resol_pos S₁ m.good_pos) p)))
  have k := c.charged Q p g
  obtain ⟨a,t,u,i,h,j⟩ := recover q _ (k.trans e)
  rw [c.hit_eq Q p g] at h
  exact j.trans (add_le_add ((loss_le _).trans k)
    (mul_le_mul_of_nonneg_left (Score.lower m p g a u i h) v.le))

#print axioms scored
end Chart
end MIPStar.GapFormal.ScalePrice.Wide
