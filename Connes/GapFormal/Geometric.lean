import Connes.GapFormal.Discount

/-! Dinur/paper/costcharge.tex eq:capoperators. Construct the positive
inverse of I−αL. The geometric probability law includes a factor 1−α. -/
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

open Fee

/-- Invert the discounted difference by finite dimensional linear algebra (eq:capoperators). -/
def resol := (LinearEquiv.ofBijective (step S) ⟨step_inj S,step_onto S⟩).symm.toLinearMap
/-- Normalize the inverse to give the geometric average (eq:capoperators). -/
def geo : Op ι →ₗ[ℝ] Op ι := (1-α) • resol S

variable (X Y : Op ι)
/-- The inverse solves the discounted equation (eq:capoperators). -/
lemma step_resol : step S (resol S X) = X :=
  (LinearEquiv.ofBijective (step S) ⟨step_inj S,step_onto S⟩).apply_symm_apply X

/-- The inverse recovers an input from its discounted difference (eq:capoperators). -/
lemma resol_step : resol S (step S X) = X := by
  apply step_inj S
  rw [step_resol]

/-- Apply the discounted difference to the normalized inverse (eq:capoperators). -/
lemma step_geo : step S (geo S X) = (1-α) • X := by
  rw [geo,LinearMap.smul_apply,map_smul,step_resol]

/-- Separate the initial term of the geometric average (eq:capoperators). -/
lemma geo_eq : geo S X = (1-α) • X + α • L S (geo S X) :=
  sub_eq_iff_eq_add.mp (step_geo S X)

/-- The geometric average preserves locality (eq:capoperators). -/
lemma geo_local (h : Local S X) : Local S (geo S X) := by
  intro Z hz
  unfold Commute SemiconjBy
  apply step_inj S
  rw [step_eq,step_eq,L_mul _ _ _ hz,mul_L _ _ _ hz,← Matrix.smul_mul,← Matrix.mul_smul,
    ← Matrix.sub_mul,← Matrix.mul_sub,← step_eq,step_geo,Matrix.smul_mul,Matrix.mul_smul,
    (h Z hz).eq]

variable {X Y}
/-- The inverse preserves Hermitian matrices (eq:capoperators). -/
lemma resol_star (h : Xᴴ = X) : (resol S X)ᴴ = resol S X := by
  apply step_inj S; rw [step_star,step_resol,h]

/-- The inverse preserves positivity (eq:capoperators). -/
lemma resol_pos (h : 0 ≤ X) : 0 ≤ resol S X := by
  apply step_order S conjTranspose_zero (resol_star S h.posSemidef.isHermitian.eq)
  rw [map_zero,step_resol]; exact h

/-- The inverse preserves order (eq:capoperators). -/
lemma resol_mono (h : X ≤ Y) : resol S X ≤ resol S Y := by
  rw [← sub_nonneg,← map_sub]
  exact resol_pos S (sub_nonneg.mpr h)

/-- The geometric average preserves positivity (eq:capoperators). -/
lemma geo_pos (h : 0 ≤ X) : 0 ≤ geo S X :=
  smul_nonneg (sub_nonneg.mpr alpha_lt.le) (resol_pos S h)

/-- The geometric average preserves order (eq:capoperators). -/
lemma geo_mono (h : X ≤ Y) : geo S X ≤ geo S Y := by
  rw [← sub_nonneg,← map_sub]
  exact geo_pos S (sub_nonneg.mpr h)

/-- The geometric average sends the identity below itself (eq:capoperators). -/
lemma geo_one : geo S 1 ≤ 1 := by
  refine step_order S (geo_pos S zero_le_one).posSemidef.isHermitian.eq conjTranspose_one ?_
  rw [step_geo,step_eq,sub_smul,one_smul]
  exact sub_le_sub le_rfl (smul_le_smul_of_nonneg_left (L_upper S) alpha_pos.le)

/-- The geometric average preserves an identity upper bound (eq:capoperators). -/
lemma geo_bound (h : X ≤ 1) : geo S X ≤ 1 := (geo_mono S h).trans (geo_one S)

#print axioms step_resol
#print axioms resol_pos
#print axioms geo_local
#print axioms geo_bound
end Channel
end MIPStar.GapFormal.ScalePrice
