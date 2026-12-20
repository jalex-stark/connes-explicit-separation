import Connes.GapFormal.MeanAction
import Connes.GapFormal.IterateBound

/-! Dinur/paper/costcharge.tex eq:capoperators. The geometric
inverse on all complex matrices via a finite-dimensional linear map.
Order comparisons only use Hermitian inputs. -/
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

/-- The discount is positive (eq:capoperators). -/
lemma alpha_pos : 0 < α := by norm_num [Fee.α,Fee.ν,Fee.d,Fee.lam,Fee.β]
/-- The discount is strictly below one (eq:capoperators). -/
lemma alpha_lt : α < 1 := by norm_num [Fee.α,Fee.ν,Fee.d,Fee.lam,Fee.β]

/-- Subtract the discounted mean channel from the identity map (eq:capoperators). -/
def step : Op ι →ₗ[ℝ] Op ι where
  toFun X := X - α • L S X
  map_add' X Y := by rw [L_add,smul_add]; abel
  map_smul' r X := by
    change _ = r • (X-α • L S X)
    rw [L_scale,smul_sub,smul_comm α]

variable {X Y : Op ι}

/-- Evaluate the discounted difference on a matrix (eq:capoperators). -/
lemma step_eq (X : Op ι) : step S X = X - α • L S X := rfl

/-- The discounted difference respects adjoints (eq:capoperators). -/
lemma step_star (X : Op ι) : step S Xᴴ = (step S X)ᴴ := by
  rw [step_eq,step_eq,L_star,conjTranspose_sub,conjTranspose_smul,star_trivial]

/-- A nonpositive discounted difference forces a Hermitian input below zero (eq:capoperators). -/
lemma step_neg (h : Xᴴ = X) (e : step S X ≤ 0) : X ≤ 0 :=
  remove_tail h alpha_pos.le alpha_lt (sub_nonpos.mp e) (L_bound S)

/-- The discounted difference reflects order on Hermitian inputs (eq:capoperators). -/
lemma step_order (h : Xᴴ = X) (k : Yᴴ = Y) (e : step S X ≤ step S Y) : X ≤ Y := by
  apply sub_nonpos.mp
  apply step_neg S (by rw [conjTranspose_sub,h,k])
  rw [map_sub]
  exact sub_nonpos.mpr e

/-- Its Hermitian kernel is trivial (eq:capoperators). -/
lemma trivial_step (h : Xᴴ = X) (e : step S X = 0) : X = 0 :=
  le_antisymm (step_neg S h e.le)
    (step_order S conjTranspose_zero h (by rw [map_zero,e]))

/-- The discounted difference is injective on all complex matrices (eq:capoperators). -/
theorem step_inj : Function.Injective (step S) := by
  intro R T g
  apply sub_eq_zero.mp
  let X := R-T
  have e : step S X = 0 := by rw [show X = R-T from rfl,map_sub,g,sub_self]
  have k : step S Xᴴ = 0 := by rw [step_star,e,conjTranspose_zero]
  have h := trivial_step S (X:=X+Xᴴ)
    (by rw [conjTranspose_add,conjTranspose_conjTranspose,add_comm])
    (by rw [map_add,e,k,add_zero])
  have f : step S (Complex.I • (X-Xᴴ)) = 0 := by
    have he : X-Xᴴ = α • L S (X-Xᴴ) :=
      sub_eq_zero.mp (by rw [← step_eq,map_sub,e,k,sub_self])
    rw [step_eq,L_cscale,smul_comm α]
    exact sub_eq_zero.mpr (congrArg (Complex.I • ·) he)
  have h' := trivial_step S (X:=Complex.I • (X-Xᴴ)) (by
    rw [conjTranspose_smul,Complex.star_def,Complex.conj_I,conjTranspose_sub,
      conjTranspose_conjTranspose,neg_smul,← smul_neg,neg_sub]) f
  have e' := sub_eq_zero.mp ((smul_eq_zero.mp h').resolve_left Complex.I_ne_zero)
  rw [← e',← two_smul ℝ] at h
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

/-- Finite dimensionality gives surjectivity (eq:capoperators). -/
theorem step_onto : Function.Surjective (step S) :=
  LinearMap.surjective_of_injective (step_inj S)

#print axioms step_order
#print axioms step_inj
#print axioms step_onto
end Channel
end MIPStar.GapFormal.ScalePrice
