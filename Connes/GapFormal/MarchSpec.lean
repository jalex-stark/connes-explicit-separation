import Connes.GapFormal.TileBound

/-! costshift.tex. Real spectral multipliers for a finite PVM. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Travel
open Signal (Draw)
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open BridgeWalsh (ip ip_self ip_sum_r ip_smul_r ip_adj ip_adj' sq_scale sq_sub sq_unit)
open BridgeHybrid (group part part_mul)
open Matrix Finset Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
local notation "N₂" => BridgeJoin.sq
local notation "U" => Draw.uniform
open BridgeJoin (sq_nonnegative)

variable {A B ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    (M : Projectors A ι) (f g : A → ℝ) (v : ι → ℂ)

/-- A diagonal multiplier, also used with the zero coefficients outside one question
(sec:freegame). -/
def diag := ∑ a, f a • M.E a

/-- Right multiplication by an outcome evaluates the diagonal coefficient (sec:freegame). -/
lemma diag_apply (a : A) : diag M f * M.E a = f a • M.E a := by
  rw [diag,Matrix.sum_mul,sum_eq_single a,Matrix.smul_mul,M.proj]
  · intro b _ h
    rw [Matrix.smul_mul,proj_orthogonal _ _ _ h,smul_zero]
  simp

/-- Real diagonal coefficients give a Hermitian operator (sec:freegame). -/
lemma herm : (diag M f)ᴴ = diag M f := by
  simp only [diag,conjTranspose_sum,conjTranspose_smul,star_trivial,proj_star]

/-- Left multiplication by an outcome evaluates the diagonal coefficient (sec:freegame). -/
lemma apply_diag (a : A) : M.E a * diag M f = f a • M.E a := by
  have h := congrArg Matrix.conjTranspose (diag_apply M f a)
  simpa only [conjTranspose_mul,proj_star,herm,conjTranspose_smul,star_trivial] using h

/-- Products of diagonal operators multiply their coefficients (sec:freegame). -/
lemma diag_mul : diag M f * diag M g = diag M (fun a => f a*g a) := by
  change diag M f * (∑ a, g a • M.E a) = _
  rw [Matrix.mul_sum]
  conv_rhs => rw [diag]
  exact sum_congr rfl fun a _ => by rw [Matrix.mul_smul,diag_apply,smul_smul,mul_comm]

/-- Subtraction of coefficients gives subtraction of diagonal operators (sec:freegame). -/
lemma diag_sub : diag M (fun a => f a - g a) = diag M f - diag M g := by
  simp only [diag,sub_smul,sum_sub_distrib]

/-- A common scalar factors out of the diagonal operator (sec:freegame). -/
lemma diag_scale (x : ℝ) : diag M (fun a => x*f a) = x • diag M f := by
  simp only [diag,Finset.smul_sum,smul_smul]

/-- Constant unit coefficients give the identity (sec:freegame). -/
lemma diag_one : diag M (fun _ => 1) = 1 := by simp only [diag,one_smul,M.sum]

/-- Projected squared norm equals the projector's quadratic form (sec:freegame). -/
lemma sq_proj (a : A) : N₂ (M.E a *ᵥ v) = ip v (M.E a *ᵥ v) := by
  rw [← ip_self,ip_adj,proj_star,mulVec_mulVec,M.proj]

/-- The outcome squared norms sum to the input squared norm (sec:freegame). -/
lemma total : ∑ a, N₂ (M.E a *ᵥ v) = N₂ v := by
  simp only [sq_proj,← ip_sum_r,← sum_mulVec,M.sum,one_mulVec,ip_self]

/-- Compute the squared norm of the diagonal action by summing the outcome weights
(sec:freegame). -/
lemma diag_sq : N₂ (diag M f *ᵥ v) = ∑ a, (f a)^2 * N₂ (M.E a *ᵥ v) := by
  rw [← ip_self,ip_adj,herm,mulVec_mulVec,diag_mul,diag,sum_mulVec,ip_sum_r]
  simp only [Matrix.smul_mulVec,ip_smul_r,sq_proj,pow_two]

#print axioms diag_mul
#print axioms total
#print axioms diag_sq
end MIPStar.GapFormal.ScalePrice.Travel
