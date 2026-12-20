import Connes.GapFormal.PinchedVariance

/-! Dinur/paper/costbatch.tex eq:credit. Expand Q_L as a sum of
losses of squares, with the same second point in the two summands. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

variable [Field F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

variable (P : Projectors A ι)

/-- Pinching commutes with a finite matrix expectation (eq:credit). -/
lemma pinch_mix (p : Draw B) (Y : B → Op ι) :
    pinch P (mix p.w Y) = mix p.w (fun b => pinch P (Y b)) := by
  simp only [pinch,← m_left,← m_right,m_sum]

/-- Pinching preserves differences (eq:credit). -/
lemma pinch_sub (U V : Op ι) :
    pinch P (U-V) = pinch P U-pinch P V := by
  simp only [pinch,Matrix.mul_sub,Matrix.sub_mul,sum_sub_distrib]

/-- Split the leakage into pinching defects and the pinched POVM deficit (eq:credit). -/
lemma leakage_eq (N : POVM B ι) :
    errorOp P N = (∑ b, defectOp P (N.E b)) + pinch P (1-∑ b, (N.E b)^2) := by
  rw [pinch_sub,pinch_one,← pinch_sum]
  simp only [errorOp,defectOp,sum_sub_distrib]
  abel

/-- Average the defects over both points and the first private line (eq:credit). -/
def leaked :=
  mix (Pts).w fun x => mix (Pts).w fun y => mix (S.lines x).w fun r =>
    ∑ b, defectOp (S.P x r) ((S.M y).E b)

/-- Mean pinching defect is positive (eq:credit). -/
lemma leaked_pos : 0 ≤ leaked S := by
  unfold leaked
  refine mix_nn (Pts).pos _ fun x => mix_nn (Pts).pos _ fun y =>
    mix_nn (S.lines x).pos _ fun r => sum_nonneg fun b _ => ?_
  exact defect_pos _ _ (mean_star _ _ _)

/-- Split the original loss into the mean defect and pinched primary variance (eq:credit). -/
theorem loss_split : lossOp S = leaked S + D S C₁ := by
  simp only [lossOp,leakage_eq,m_add,leaked,D]
  congr 1
  refine m_cong _ fun x => ?_
  rw [m_flip]
  refine m_cong _ fun r => ?_
  simp only [Channel.variance,primary,← pinch_mix,m_sub,m_const,pinch_sub,pinch_one]

/-- The loss also covers the defect plus the mean channel applied to variance (eq:credit). -/
theorem loss_lower : leaked S + L S C₁ ≤ lossOp S := by
  rw [loss_split]
  exact add_le_add le_rfl (compare_channels S _ (Player.primary_pos _))

#print axioms leaked_pos
#print axioms loss_split
#print axioms loss_lower
end Grove
end MIPStar.GapFormal.ScalePrice
