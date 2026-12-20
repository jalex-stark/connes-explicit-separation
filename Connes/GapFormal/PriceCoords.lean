import Connes.GapFormal.SpectralPrice

/-! Dinur/paper/costweighted.tex, real spectral coordinates for
eq:bothprice. Both real components use exactly the same eigenvalue. -/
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

open BridgeLift Unitary
namespace Components
variable (h : 0 ≤ T) (x y : ι → ℂ) (k : ι × Bool)

/-- Unitary matrix of eigenvectors of the positive operator (eq:bothprice). -/
def basis := h.posSemidef.isHermitian.eigenvectorUnitary.val
/-- Read one real or imaginary component in the eigenbasis (eq:bothprice). -/
def read := if k.2 then (((basis h)ᴴ *ᵥ x) k.1).re else (((basis h)ᴴ *ᵥ x) k.1).im

/-- The eigenvectors span the ambient space (eq:bothprice). -/
lemma complete : basis h * (basis h)ᴴ = 1 :=
  h.posSemidef.isHermitian.eigenvectorUnitary.property.2

/-- The eigenvectors are orthonormal (eq:bothprice). -/
lemma orth : (basis h)ᴴ * basis h = 1 :=
  h.posSemidef.isHermitian.eigenvectorUnitary.property.1

/-- Compute the real inner product in these coordinates (eq:bothprice). -/
lemma inner : ip x y = ∑ q, read h x q * read h y q := by
  have e : ip ((basis h)ᴴ *ᵥ x) ((basis h)ᴴ *ᵥ y) = ip x y := by
    rw [ip_adj,conjTranspose_conjTranspose,mulVec_mulVec,complete,one_mulVec]
  rw [← e,real_pair,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,read,if_true,Bool.false_eq_true,if_false]

/-- Compute the squared norm in these coordinates (eq:bothprice). -/
lemma square : N₂ x = ∑ q, (read h x q)^2 := by
  simp only [pow_two,← inner,ip_self]

/-- Reading a component preserves subtraction (eq:bothprice). -/
lemma minus : read h (x-y) k = read h x k-read h y k := by
  simp only [read,mulVec_sub,Pi.sub_apply,Complex.sub_re,Complex.sub_im]
  split <;> rfl

/-- Reading a component preserves addition (eq:bothprice). -/
lemma plus : read h (x+y) k = read h x k+read h y k := by
  simp only [read,mulVec_add,Pi.add_apply,Complex.add_re,Complex.add_im]
  split <;> rfl

/-- Reading a component preserves real scaling (eq:bothprice). -/
lemma scalar (r : ℝ) : read h (r • x) k = r*read h x k := by
  simp only [read,Matrix.mulVec_smul,Pi.smul_apply,Complex.real_smul]
  split <;> simp

/-- A spectral multiplier acts by scalar multiplication in each component (eq:bothprice). -/
lemma apply_diag (f : ι → ℝ) :
    read h (act h f *ᵥ x) k = f k.1*read h x k := by
  have e : (basis h)ᴴ * act h f = diagonal (Complex.ofReal ∘ f)*(basis h)ᴴ := by
    change (basis h)ᴴ * (basis h * _ * (basis h)ᴴ) = _
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,orth,Matrix.one_mul]
  have g : (basis h)ᴴ *ᵥ act h f *ᵥ x =
      diagonal (Complex.ofReal ∘ f) *ᵥ (basis h)ᴴ *ᵥ x := by
    rw [mulVec_mulVec,e,mulVec_mulVec]
  simp only [read,g]
  simp only [mulVec_diagonal,Function.comp_apply]
  split <;> simp

/-- The original operator acts by its eigenvalue in each component (eq:bothprice). -/
lemma apply_T : read h (T *ᵥ x) k = eig h k.1*read h x k := by
  simpa only [act_eig] using apply_diag h x k (eig h)

#print axioms inner
#print axioms apply_diag
end Components
end Channel
end MIPStar.GapFormal.ScalePrice
