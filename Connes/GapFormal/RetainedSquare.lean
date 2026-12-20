import Connes.GapFormal.GeoReserve

/-! Dinur/paper/costweighted.tex, the second insertion. Keep the
opposite variance, and complete the two squares before eq:bothprice. -/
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

open Fee
variable [DecidableEq ι]

variable {T U C V N E : Op ι}

open BridgeLift
namespace Joint
variable (j : Joint T U C V N E)

/-- Fraction of the mixed variance used to complete the squares (eq:bothprice). -/
def Z (C : Op ι) := (η/2) • C
/-- Apply the geometric weight after the shifted survival operator (eq:bothprice). -/
def X := j.W*(1-T+Z C)

include j in
/-- The scaled variance is Hermitian (eq:bothprice). -/
lemma Z_star : (Z C)ᴴ = Z C := by
  rw [Z,conjTranspose_smul,star_trivial,j.cp.posSemidef.isHermitian.eq]

include j in
/-- Combine the two products using commutation with the spent effect (eq:bothprice). -/
lemma two_Z : N*Z C + Z C*N = η • (N*C) := by
  rw [Z,Matrix.mul_smul,Matrix.smul_mul,j.nc.eq]
  module

/-- Expand the shifted squares and cancel their common terms (eq:bothprice). -/
lemma split_squares (P Z : Op ι) :
    (T-Z)*N*(T-Z) + (1-T+Z)*(P-N)*(1-T+Z) =
    (1-T)*P*(1-T) + ((1-T)*P*Z + Z*P*(1-T) + Z*P*Z)
      - (1-T)*N*(1-T) + T*N*T - (N*Z+Z*N) := by
  noncomm_ring

/-- Terms left outside the two shifted squares (eq:bothprice). -/
def initial := j.G + η • C - (1-T)*j.P*Z C - Z C*j.P*(1-T) - Z C*j.P*Z C

/-- Bound the initial terms and the two squares by the available price (eq:bothprice). -/
lemma first_bound :
    j.initial + ((T-Z C)*N*(T-Z C) + (1-T+Z C)*(j.P-N)*(1-T+Z C)) ≤
    (Fee.c+2) • T - E := by
  rw [initial,split_squares,j.two_Z,j.G_eq]
  have he := smul_le_smul_of_nonneg_right eta_range.2
    (j.free.mul_nonneg (sub_nonneg.mpr j.nu) j.cp)
  rw [one_smul,Matrix.sub_mul,Matrix.one_mul] at he
  have e := j.start
  rw [Matrix.sub_mul (1 : Op ι) N C,Matrix.one_mul] at e
  rw [← sub_nonneg]
  convert add_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr e) using 1
  rw [add_smul]
  simp only [smul_sub]
  abel

/-- Use the saved reserve inside the shifted survival sandwich (eq:bothprice). -/
lemma hold :
    j.Xᴴ * reserve T U * j.X ≤ (1-T+Z C)*(j.P-N)*(1-T+Z C) := by
  have h := HS.push_le j.save (1-T+Z C)
  rw [conjTranspose_add,j.ys,j.Z_star] at h
  rw [X,conjTranspose_mul,j.W_star,conjTranspose_add,j.ys,j.Z_star]
  simpa only [Matrix.mul_assoc,saved] using h

/-- Keep the conjugated reserve after dropping a positive square (eq:bothprice). -/
theorem advance :
    j.initial + j.Xᴴ * reserve T U * j.X ≤ (Fee.c+2) • T - E := by
  have e := self_nn j.np (show (T-Z C)ᴴ = T-Z C by
    rw [conjTranspose_sub,j.tp.posSemidef.isHermitian.eq,j.Z_star])
  exact (add_le_add le_rfl (j.hold.trans (le_add_of_nonneg_left e))).trans j.first_bound

#print axioms first_bound
#print axioms advance
end Joint
end Channel
end MIPStar.GapFormal.ScalePrice
