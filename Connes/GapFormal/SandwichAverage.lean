import Connes.GapFormal.JointVariance

/-! Dinur/paper/costweighted.tex. The two channels on primary
operators. A conditional average in an insertion costs a positive square. -/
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
variable {F A B ι κ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]

variable [DecidableEq ι] [Nonempty F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))

variable (X : Op ι)

/-- Sandwich the input by the averaged point effects (sec:weighted). -/
def L := mix (Pts).w fun z => ∑ a, (S.M z).E a * X * (S.M z).E a
/-- Average the pinching by the actual line projectors (sec:weighted). -/
def D := mix (Pts).w fun z => mix (S.lines z).w fun w => HS.pinch (S.P z w) X

omit [DecidableEq ι] in
/-- A sandwich by the mean is bounded by the mean sandwich on positive inputs (sec:weighted). -/
lemma mean_sandwich (p : Draw A) (T : A → Op ι) (h : ∀ a, (T a)ᴴ = T a) (g : 0 ≤ X) :
    mix p.w T * X * mix p.w T ≤ mix p.w (fun a => T a * X * T a) := by
  have e : 0 ≤ mix p.w (fun a => (T a - mix p.w T)*X*(T a - mix p.w T)) := by
    refine mix_nn p.pos _ fun a => self_nn g ?_
    rw [conjTranspose_sub,h,m_herm p T h]
  simp only [Matrix.sub_mul,Matrix.mul_sub,m_sub,m_left,m_right,m_const] at e
  exact sub_nonneg.mp (by convert e using 1; abel)

/-- Compare the mean measurement channel with the line pinching channel (sec:weighted). -/
theorem compare_channels (h : 0 ≤ X) : L S X ≤ D S X := by
  unfold L D
  refine m_mono _ fun z => ?_
  simp only [HS.pinch,m_sum]
  exact sum_le_sum fun a _ => mean_sandwich X (S.lines z)
    (fun w => (S.P z w).E a) (fun w => (HS.orth _ _).star) h

/-- The mean measurement channel preserves order (sec:weighted). -/
lemma L_mono {X Y : Op ι} (h : X ≤ Y) : L S X ≤ L S Y := by
  unfold L
  refine m_mono _ fun z => sum_le_sum fun a _ => ?_
  simpa only [mean_star] using HS.push_le h ((S.M z).E a)

/-- The line pinching channel preserves order (sec:weighted). -/
lemma D_mono {X Y : Op ι} (h : X ≤ Y) : D S X ≤ D S Y := by
  unfold D
  exact m_mono _ fun z => m_mono _ fun w => HS.pinch_mono _ h

/-- The line pinching channel fixes the identity (sec:weighted). -/
lemma D_one : D S 1 = 1 := by simp only [D,HS.pinch_one,m_const]

/-- The image of the identity records the primary variance (sec:weighted). -/
lemma L_one : L S 1 = 1 - variance (primary S) := by
  simp only [L,variance,primary,Matrix.mul_one,pow_two,sub_sub_cancel]

/-- The mean measurement channel preserves positivity (sec:weighted). -/
lemma L_pos (h : 0 ≤ X) : 0 ≤ L S X := by
  simpa [L,mix] using L_mono S h

/-- The line pinching channel preserves positivity (sec:weighted). -/
lemma D_pos (h : 0 ≤ X) : 0 ≤ D S X :=
  (L_pos S X h).trans (compare_channels S X h)

#print axioms compare_channels
#print axioms L_one
#print axioms D_pos
end Channel
end MIPStar.GapFormal.ScalePrice
