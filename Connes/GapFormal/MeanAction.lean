import Connes.GapFormal.ViewInsertion

/-! Dinur/paper/costcharge.tex eq:capoperators. Linear structure
and covariance of the primary directional channel. -/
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

variable (X Y : Op ι)

/-- The mean channel preserves sums (eq:capoperators). -/
lemma L_add : L S (X+Y) = L S X+L S Y := by
  simp only [L,Matrix.mul_add,Matrix.add_mul,sum_add_distrib,m_add]

/-- The mean channel preserves differences (eq:capoperators). -/
lemma L_sub : L S (X-Y) = L S X-L S Y := by
  simp only [L,Matrix.mul_sub,Matrix.sub_mul,sum_sub_distrib,m_sub]

/-- Real scaling commutes with the mean channel (eq:capoperators). -/
lemma L_scale (t : ℝ) : L S (t • X) = t • L S X := by
  simp only [L,Matrix.mul_smul,Matrix.smul_mul,← Finset.smul_sum,m_scale]

/-- Complex scaling commutes with the mean channel (eq:capoperators). -/
lemma L_cscale (t : ℂ) : L S (t • X) = t • L S X := by
  simp only [L,Matrix.mul_smul,Matrix.smul_mul,← Finset.smul_sum,mix]
  rw [Finset.smul_sum]
  exact sum_congr rfl fun x _ => smul_comm _ t _

/-- The mean channel respects adjoints (eq:capoperators). -/
lemma L_star : L S Xᴴ = (L S X)ᴴ := by
  simp only [L,mix,conjTranspose_sum,conjTranspose_smul,star_trivial,conjTranspose_mul,
    mean_star,Matrix.mul_assoc]

/-- The mean channel sends the identity below itself (eq:capoperators). -/
lemma L_upper : L S 1 ≤ 1 :=
  (compare_channels S 1 zero_le_one).trans_eq (D_one S)

/-- The mean channel preserves a nonnegative scalar upper bound (eq:capoperators). -/
lemma L_bound {A : Op ι} (r : ℝ) (hr : 0 ≤ r) (h : A ≤ r • (1 : Op ι)) :
    L S A ≤ r • (1 : Op ι) := by
  refine (L_mono S h).trans ?_
  rw [L_scale]
  exact smul_le_smul_of_nonneg_left (L_upper S) hr

/-- Move a remote right factor outside the channel (eq:capoperators). -/
lemma L_mul (h : side S Y) : L S (X*Y) = L S X*Y := by
  have e (z a) : (S.M z).E a * (X*Y) * (S.M z).E a =
      (S.M z).E a * X * (S.M z).E a * Y := by
    simp only [Matrix.mul_assoc,(mean_comm S h z a).eq]
  simp only [L,e,← Matrix.sum_mul,m_right]

/-- Move a remote left factor outside the channel (eq:capoperators). -/
lemma mul_L (h : side S Y) : L S (Y*X) = Y*L S X := by
  have e (z a) : (S.M z).E a * (Y*X) * (S.M z).E a =
      Y * ((S.M z).E a * X * (S.M z).E a) := by
    simp only [← Matrix.mul_assoc,(mean_comm S h z a).eq]
  simp only [L,e,← Matrix.mul_sum,m_left]

#print axioms L_bound
#print axioms L_mul
#print axioms mul_L
end Channel
end MIPStar.GapFormal.ScalePrice
