import Connes.GapFormal.TraceOrder

/-! Dinur/paper/costcoherent.tex eq:coherent. Polar coordinates for
arbitrary rectangular matrices. Use a contraction, so no padding or
extension of an isometry is required on the zero eigenspace. -/
noncomputable section
namespace MIPStar.GapFormal.HS
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {ι κ τ θ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype θ]

open Connes.Dinur.BridgeLift Real

variable [DecidableEq ι] {A : Op ι}

/-- Spectral square root on the original space (eq:coherent). -/
def root (h : 0 ≤ A) := act h (fun i => √(eig h i))

/-- The spectral square root is positive (eq:coherent). -/
lemma root_pos (h : 0 ≤ A) : 0 ≤ root h := by
  rw [← map_zero (act h)]
  exact act_mono h (fun i => sqrt_nonneg _)

/-- The spectral square root is self-adjoint (eq:coherent). -/
lemma root_star (h : 0 ≤ A) : (root h)ᴴ = root h := act_hermitian h _

/-- Squaring the spectral root recovers the original matrix (eq:coherent). -/
lemma root_sq (h : 0 ≤ A) : root h*root h = A := by
  rw [root,← map_mul]
  refine Eq.trans ?_ (act_eig h)
  apply congrArg
  funext i
  exact mul_self_sqrt (eig_nonneg h i)

/-- Reciprocal square root with zero on the kernel (eq:coherent). -/
private def inverseRoot (h : 0 ≤ A) := act h (fun i => (√(eig h i))⁻¹)

/-- The inverse square root normalizes to a contraction on the support (eq:coherent). -/
private lemma bound (h : 0 ≤ A) : inverseRoot h*A*inverseRoot h ≤ 1 := by
  have e : inverseRoot h*act h (eig h)*inverseRoot h ≤ act h 1 := by
    rw [inverseRoot,← map_mul,← map_mul]
    apply act_mono
    intro i
    change (√(eig h i))⁻¹*eig h i*(√(eig h i))⁻¹ ≤ 1
    rcases (eig_nonneg h i).eq_or_lt with hi|hi
    · rw [← hi]; norm_num
    · have hv := sqrt_pos.mpr hi
      field_simp
      rw [sq_sqrt hi.le]
  rwa [act_eig,map_one] at e

/-- Multiplication by the root after the inverse root preserves the original operator
(eq:coherent). -/
private lemma cover (h : 0 ≤ A) : A*inverseRoot h*root h = A := by
  have e : act h (eig h)*inverseRoot h*root h = act h (eig h) := by
    rw [inverseRoot,root,← map_mul,← map_mul]
    apply congrArg
    funext i
    change eig h i*(√(eig h i))⁻¹*√(eig h i) = eig h i
    rcases (eig_nonneg h i).eq_or_lt with hi|hi
    · rw [← hi]; norm_num
    · rw [mul_assoc,inv_mul_cancel₀ (sqrt_pos.mpr hi).ne',mul_one]
  rwa [act_eig] at e

/-- Polar factors of Y, allowing a rectangular partial isometry (eq:coherent). -/
structure Polar (Y : Matrix κ ι ℂ) where
  X : Op ι
  V : Matrix κ ι ℂ
  pos : 0 ≤ X
  gram : X*X = Yᴴ*Y
  contract : Vᴴ*V ≤ 1
  factor : V*X = Y

/-- A rectangular polar decomposition using a contractive partial factor (eq:coherent). -/
def polar (Y : Matrix κ ι ℂ) : Polar Y := by
  have h := gram_nn Y
  refine ⟨root h,Y*inverseRoot h,root_pos h,root_sq h,?_,?_⟩
  · rw [conjTranspose_mul,show (inverseRoot h)ᴴ = inverseRoot h from act_hermitian h _,
      ← Matrix.mul_assoc,Matrix.mul_assoc _ Yᴴ]
    exact bound h
  · have e : Yᴴ*(Y*inverseRoot h*root h-Y) = 0 := by
      rw [Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,cover h,sub_self]
    apply sub_eq_zero.mp
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    rw [conjTranspose_sub,Matrix.sub_mul,e,conjTranspose_mul,conjTranspose_mul,
      Matrix.mul_assoc,Matrix.mul_assoc,e,Matrix.mul_zero,Matrix.mul_zero,sub_self]

namespace Polar
variable {Y : Matrix κ ι ℂ} (p : Polar Y)

/-- The positive polar factor is self-adjoint (eq:coherent). -/
lemma star : p.Xᴴ = p.X := p.pos.posSemidef.isHermitian.eq
/-- The positive polar factor has the original Hilbert–Schmidt norm (eq:coherent). -/
lemma square : sqF p.X = sqF Y := by rw [sqF,dot,p.star,p.gram]; rfl

/-- The positive polar factor preserves the norm after any right multiplication (eq:coherent). -/
theorem remove (Z : Matrix ι τ ℂ) : sqF (p.X*Z) = sqF (Y*Z) := by
  simp only [sqF,dot,conjTranspose_mul,p.star,← Matrix.mul_assoc]
  rw [Matrix.mul_assoc Zᴴ p.X p.X,p.gram,← Matrix.mul_assoc]

end Polar

#print axioms root_sq
#print axioms polar
#print axioms Polar.remove
end MIPStar.GapFormal.HS
