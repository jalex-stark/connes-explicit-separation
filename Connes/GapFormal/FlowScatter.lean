import Connes.GapFormal.FlowMeans

/-! Directional fluctuation of an effect and the terminal cost,
costreuse.tex following eq:returnscalar. -/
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

namespace Flow
open Fee Bill
open scoped Matrix.Norms.L2Operator

variable [Nonempty F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

variable (T X : Op ι) (V : Action F ι)


/-- Deviation of a line outcome from its point mean (eq:returnscalar). -/
def fluct (x : Point F) (l : Line F) (i : F) :=
  letter S x l i - (S.M x).E i

omit [Nonempty F] in
/-- Every line deviation is Hermitian (eq:returnscalar). -/
lemma fluct_star (x : Point F) (l : Line F) (i : F) :
    (fluct S x l i)ᴴ = fluct S x l i := by
  rw [fluct,conjTranspose_sub,mean_star,(letter_orth S x l i).star]

omit [DecidableEq ι] in
/-- Expand the average of the centered sandwiches (eq:returnscalar). -/
lemma scatter (p : Draw A) (Y : A → Op ι) :
    mix p.w (fun i => (Y i-mix p.w Y)*X*(Y i-mix p.w Y)) =
    mix p.w (fun i => Y i*X*Y i) - mix p.w Y*X*mix p.w Y := by
  simp only [Matrix.mul_sub,Matrix.sub_mul,m_sub,m_left,m_right,m_const]
  abel

/-- Express the difference of channels using the line deviations (eq:returnscalar). -/
lemma fluct_pair : D S X-L S X =
    agg S fun x l i => fluct S x l i*X*fluct S x l i := by
  rw [D,L,← m_sub,agg]
  apply m_cong
  intro x
  simp only [pinch,m_sum,← sum_sub_distrib]
  exact sum_congr rfl fun i _ =>
    (scatter X (S.lines x) (fun l => letter S x l i)).symm

omit [DecidableEq ι] in
/-- Bound a single mixed directional trace by its square contribution (eq:returnscalar). -/
lemma drift_atom (b : Xᴴ = X) {U : Op ι} (u : Uᴴ = U) :
    tr (X*(U*X*U)) ≤ tr (U*(X*X)*U) := by
  have e := tr_sq_le (X*U)
  rw [sqF,dot,conjTranspose_mul,b,u] at e
  simpa only [Matrix.mul_assoc] using e

/-- Pay for the directional correction using the primary variance (eq:returnscalar). -/
lemma drift_le (b : Xᴴ = X) : drift S X ≤ tr (C₁*(X*X)) := by
  rw [drift,← fluct_mass,fluct_pair,fluct_pair,agg_l,tr_agg,tr_agg]
  exact sum_mono S fun x l i => drift_atom X b (fluct_star S x l i)

/-- Test the stopping inequality with the primary common action (eq:returnscalar). -/
theorem Stopped.test (k : Stopped S T) (b : 0 ≤ X) :
    tr ((1-T)*(X*X)) ≤ lam*energy S X + lam/2*tr (C₁*(X*X)) := by
  have h := k b (primary_valid S)
  have e := effort_mean S X b.posSemidef.isHermitian.eq
  have f := drift_le S X b.posSemidef.isHermitian.eq
  linarith only [h,congrArg (fun t : ℝ => lam*t) e,
    mul_le_mul_of_nonneg_left f lam_pos.le]

#print axioms drift_le
#print axioms Stopped.test
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice
