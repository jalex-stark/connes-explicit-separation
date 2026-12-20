import Connes.GapFormal.RampAverage

/-! costreuse.tex eq:returnflow with costrest.tex retained penalty.
The right side of the static comparison is a quadratic form. -/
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

namespace Ramp
open BridgeLift Bill Penalty Set
open scoped Matrix.Norms.L2Operator
variable {u : ℝ} {G : ℝ → Op ι} {V : Op ι}

variable [Nonempty F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
open Fee

/-- Price operator P of the return argument. K is the source charge (eq:returnflow). -/
def priceOp (K : Op ι) := (1/(β-1)) • geo S K

/-- A positive charge gives a positive price operator (eq:returnflow). -/
lemma price_pos {K : Op ι} (h : 0 ≤ K) : 0 ≤ priceOp S K :=
  smul_nonneg (by norm_num [β]) (geo_pos S h)

/-- Write the normalized price as a multiple of the resolvent (eq:returnflow). -/
lemma price_eq (K : Op ι) : priceOp S K = (1/f₀) • resol S K := by
  rw [priceOp,geo,LinearMap.smul_apply,smul_smul]
  norm_num [f₀,β,lam,α,ν,Fee.d]

/-- Static quadratic cost of a cutoff against a price operator (eq:returnflow). -/
def digest (P X : Op ι) := β^2/(2*θ) * tr (P*X^2) + ce*β^2*energy S X

/-- Pointwise retained-penalty bound at all matrix contractions (eq:returnflow). -/
def Static (K : Op ι) : Prop :=
  ∀ (X : Op ι) (h : 0 ≤ X), X ≤ 1 → reward h ≤ digest S (priceOp S K) X

/-- The averaged pinching channel preserves continuity of paths (eq:returnflow). -/
lemma continuous_D (h : Continuous G) : Continuous (fun u => D S (G u)) := by
  unfold D mix HS.pinch
  exact continuous_finset_sum _ fun _ _ => continuous_const.smul
    (continuous_finset_sum _ fun _ _ => continuous_const.smul
      (continuous_finset_sum _ fun _ _ => (continuous_const.mul h).mul continuous_const))

variable {Z : ℝ → Op ι} (k : Path G Z)
include k

/-- The volume weighted square extends continuously (eq:returnflow). -/
lemma path_square : Continuous (fun u => volumeWeight u • (G u)^2) := by
  simp_rw [pow_two,← Matrix.smul_mul]
  exact k.weighted.mul k.cont

/-- The volume weighted quadratic score extends continuously (eq:returnflow). -/
lemma path_score : Continuous (fun u => volumeWeight u * score (G u)) := by
  simp_rw [score,mul_add,mul_left_comm (volumeWeight _) _ (tr _),← tr_smul (volumeWeight _)]
  exact (continuous_const.mul (continuous_tr k.weighted)).add
    (continuous_const.mul (continuous_tr (path_square k)))

/-- The volume weighted energy extends continuously (eq:returnflow). -/
lemma path_energy : Continuous (fun u => volumeWeight u * energy S (G u)) := by
  simp_rw [energy,mul_sub,← tr_smul,← Matrix.smul_mul]
  exact (continuous_tr (k.weighted.mul k.cont)).sub
    (continuous_tr (k.weighted.mul (continuous_D S k.cont)))

/-- The full weighted static cost extends continuously (eq:returnflow). -/
lemma path_digest (P : Op ι) :
    Continuous (fun u => volumeWeight u * digest S P (G u)) := by
  simp_rw [digest,mul_add,mul_left_comm (volumeWeight _) _ (tr _),
    mul_left_comm (volumeWeight _) _ (energy _ _),← tr_smul (volumeWeight _),← Matrix.mul_smul]
  exact (continuous_const.mul (continuous_tr (continuous_const.mul (path_square k)))).add
    (continuous_const.mul (path_energy S k))

#print axioms price_eq
#print axioms path_digest
end Ramp
end Grove
end MIPStar.GapFormal.ScalePrice
