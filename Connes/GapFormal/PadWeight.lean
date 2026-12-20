import Connes.GapFormal.PadReview

/-! costdirections.tex eq:momentgoal. Readout for a density on the raw line player. -/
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

/-- Weight of a padded directional outcome against the density (eq:momentgoal). -/
def weight (X : Op ι) (x : Point E) (d : V F × F) (j : E) :=
  tr (Flow.letter S₁ x (c.prompt (c.proj x) d) j*X)

omit [Fintype Z] [AddCommGroup Z] [Module F Z]
/-- The weight at an encoded scalar equals its raw conditional probability (eq:momentgoal). -/
lemma report_weight (x : Point E) (d : V F × F) (i : F) :
    (nearby μ (c.proj x) d).w i = c.weight Q X x d (c.send i) := by
  unfold weight Flow.letter prompt
  rw [observed]
  simp only [nearby,localLaw,Draw.map,Signal.push,measured,HS.coarse,BridgeHybrid.group,
    BridgeHybrid.part,Matrix.sum_mul,tr_sum,c.send.injective.eq_iff]
  refine sum_congr rfl fun a _ => ?_
  split <;> simp [tr]

/-- Unused directional outcomes have zero weight (eq:momentgoal). -/
lemma report_zero (x : Point E) (d : V F × F) (j : E) (h : ∀ i, c.send i ≠ j) :
    c.weight Q X x d j = 0 := by
  unfold weight Flow.letter prompt
  rw [observed]
  simp [HS.coarse,BridgeHybrid.group,BridgeHybrid.part,h,tr]

/-- Compute the point effect by averaging the directional weights (eq:momentgoal). -/
lemma point_mean (x : Point E) (j : E) :
    tr (((S₁).M x).E j*X) = (Dirs).E (fun d => c.weight Q X x d j) := by
  rw [Scan.M,Leakage.avg]
  simp only [← m_right,mixed_trace]
  change ((Dirs).map (c.prompt (c.proj x))).E
    (fun w => tr (((S₁).P x w).E j*X)) = _
  rw [Draw.map_E]
  rfl

/-- The mean effect at an encoded value has the raw point probability (eq:momentgoal). -/
lemma point_weight (x : Point E) (i : F) :
    (pointLaw μ (c.proj x)).w i = tr (((S₁).M x).E (c.send i)*X) := by
  rw [point_mean]
  exact (Dirs).cong fun d => c.report_weight Q p g x d i

/-- Unused point letters have zero weight (eq:momentgoal). -/
lemma point_zero (x : Point E) (j : E) (h : ∀ i, c.send i ≠ j) :
    tr (((S₁).M x).E j*X) = 0 := by
  rw [point_mean]
  simp only [c.report_zero Q x _ j h,Draw.const]

#print axioms report_weight
#print axioms point_weight
#print axioms point_zero
end Chart
end MIPStar.GapFormal.ScalePrice.Wide
