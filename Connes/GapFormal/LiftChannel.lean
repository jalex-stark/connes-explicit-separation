import Connes.GapFormal.Actor

/-! Dinur/paper/costweighted.tex eq:finalbatch. Pinching, the
local mean and the geometric inverse commute with tensor extension. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Channel
open Wire Hash Leakage
variable {F A B ι κ τ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι]
  [Fintype κ] [Fintype τ]

variable [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]

namespace Actor
variable (l : Actor ι τ) (r : Actor κ τ) (S : Scan F ι) (H : Scan F κ)
  (X : Op ι)

/-- Transporting to opposite factors yields commuting line measurements (eq:finalbatch). -/
lemma opposed (h : Opposite l r) : Oppose (l.reader S) (r.reader H) :=
  fun _ _ _ _ _ _ => (h _ _).symm

/-- A report on the opposite factor commutes with each line outcome (eq:finalbatch). -/
lemma remote (h : Opposite l r) (Q : Projectors Digest κ) :
    (l.reader S).free (r.pvm Q) := fun _ _ _ _ => (h _ _).symm

/-- The action preserves the averaged point measurement (eq:finalbatch). -/
lemma mean_op (z : Point F) (a : F) :
    ((l.reader S).M z).E a = l.op ((S.M z).E a) :=
  l.mix_op (S.lines z) fun w => (S.P z w).E a

/-- The action intertwines pinching by the corresponding projectors (eq:finalbatch). -/
lemma pinch_op (P : Projectors A ι) :
    HS.pinch (l.pvm P) (l.op X) = l.op (HS.pinch P X) := by
  simp only [HS.pinch,pvm,map_sum,map_mul]

variable [Field F]

/-- The action preserves the primary variance (eq:finalbatch). -/
lemma var_op :
    variance (primary (l.reader S)) = l.op (variance (primary S)) := by
  simp only [variance,primary,mean_op,← map_pow,← map_sum,mix_op,map_sub,map_one]

/-- Line pinching commutes with passage to the joint system (eq:finalbatch). -/
lemma D_op :
    D (l.reader S) (l.op X) = l.op (D S X) := by
  unfold D
  change (mix _ (fun z => mix (S.lines z).w fun w => HS.pinch (l.pvm (S.P z w)) _)) = _
  simp only [pinch_op,mix_op]

/-- The mean channel commutes with passage to the joint system (eq:finalbatch). -/
lemma L_op : L (l.reader S) (l.op X) = l.op (L S X) := by
  simp only [L,mean_op,← map_mul,← map_sum,mix_op]

/-- The action preserves the original leakage operator (eq:finalbatch). -/
lemma loss_op :
    lossOp (l.reader S) = l.op (lossOp S) := by
  unfold lossOp
  have e (z w y) : errorOp ((l.reader S).P z w) ((l.reader S).M y) =
      l.op (errorOp (S.P z w) (S.M y)) := by
    simp only [errorOp,mean_op]
    change 1 - ∑ a, (HS.pinch (l.pvm (S.P z w)) (l.op ((S.M y).E a)))^2 = _
    simp only [pinch_op,map_sub,map_one,map_sum,map_pow]
  simp only [e,mix_op]
  rfl

/-- The action intertwines the geometric averages (eq:finalbatch). -/
lemma geo_op :
    geo (l.reader S) (l.op X) = l.op (geo S X) := by
  apply step_inj (l.reader S)
  rw [step_geo,step_eq,L_op,← map_smul l.op Fee.α,← map_sub,← step_eq,step_geo,map_smul]

/-- The action preserves the spent effect (eq:finalbatch). -/
lemma spent_op : spent (l.reader S) = l.op (spent S) := by
  rw [spent,loss_op,← map_one l.op,← map_sub,geo_op,spent,map_sub l.op]

#print axioms var_op
#print axioms D_op
#print axioms loss_op
#print axioms spent_op
end Actor
end Channel
end MIPStar.GapFormal.ScalePrice
