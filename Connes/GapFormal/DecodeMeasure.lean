import Connes.GapFormal.DecodeLaw

/-! costdirections.tex. Evaluate the report distributions against a density. -/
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


/-- Distribution of a line measurement evaluated against a density (sec:directions). -/
def measured (w : Line F) : Draw (Word F) where
  w i := tr ((M.line w).E i*X)
  pos i := positive_pair ((M.line w).pos i) p
  total := by rw [← tr_sum,← Matrix.sum_mul,(M.line w).sum,Matrix.one_mul,g]

/-- Read a directional probability as the trace against a scalar projector (sec:directions). -/
lemma report_weight (x : Point F) (u i : F) :
    (nearby (measured M p g) (chart s x) u).w i =
    tr (Flow.letter S₁ x (name (chart s x) u) i*X) := by
  simp only [nearby,localLaw,Draw.map,Signal.push,measured,Flow.letter,scan,Bundle.geometry,
    Codes.scalar,HS.coarse,BridgeHybrid.group,BridgeHybrid.part,Matrix.sum_mul,tr_sum]
  refine sum_congr rfl fun a _ => ?_
  split <;> simp [tr]

/-- Read a point probability as the trace against a mean point effect (sec:directions). -/
lemma point_weight (x : Point F) (i : F) :
    (pointLaw (measured M p g) (chart s x)).w i = tr (((S₁).M x).E i*X) := by
  rw [Scan.M,Leakage.avg]
  simp only [← m_right,mixed_trace]
  change (Par).E (fun u => (nearby (measured M p g) (chart s x) u).w i) =
    (through (chart s) x).E (fun w => tr (((S₁).P x w).E i*X))
  rw [through,Draw.map_E]
  exact (Par).cong fun u => report_weight s b M p g x u i

#print axioms measured
#print axioms report_weight
#print axioms point_weight
end Decode
end Grove
end MIPStar.GapFormal.ScalePrice
