import Connes.Dinur.Bridge
import Connes.Dinur.BridgeLift.Quadrature

/-! Finite spectral calculus on the common complex input space. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgeLift
open MIPStar.Connes.Dinur.Bridge
open Matrix Unitary
open scoped MatrixOrder ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Op ι}

/-- Eigenvalues, with one entry per basis vector including the nullspace. -/
def eig (h : 0 ≤ A) : ι → ℝ := h.posSemidef.isHermitian.eigenvalues

lemma eig_nonneg (h : 0 ≤ A) (i : ι) : 0 ≤ eig h i :=
  h.posSemidef.eigenvalues_nonneg i

/-- Express a real diagonal in the eigenbasis of A as a matrix on the input space. -/
def act (h : 0 ≤ A) : (ι → ℝ) →ₐ[ℝ] Op ι where
  toFun f := conjStarAlgAut ℂ _ h.posSemidef.isHermitian.eigenvectorUnitary
    (diagonal (Complex.ofReal ∘ f))
  map_zero' := by simp [Function.comp_def, Pi.zero_def]
  map_one' := by simp [Function.comp_def, Pi.one_def]
  map_add' f g := by
    simp only [← map_add, Function.comp_def, Pi.add_apply, Complex.ofReal_add, diagonal_add]
  map_mul' f g := by
    simp only [← map_mul, Function.comp_def, Pi.mul_apply, Complex.ofReal_mul, diagonal_mul_diagonal]
  commutes' r := by
    change conjStarAlgAut ℂ _ h.posSemidef.isHermitian.eigenvectorUnitary
      (algebraMap ℝ (Op ι) r) = _
    rw [conjStarAlgAut_apply, Algebra.right_comm, ← Unitary.coe_star,
      Unitary.coe_mul_star_self, one_mul]

lemma act_eig (h : 0 ≤ A) : act h (eig h) = A :=
  h.posSemidef.isHermitian.spectral_theorem.symm

lemma act_hermitian (h : 0 ≤ A) (f : ι → ℝ) : (act h f)ᴴ = act h f := by
  change star (conjStarAlgAut ℂ _ h.posSemidef.isHermitian.eigenvectorUnitary
    (diagonal (Complex.ofReal ∘ f))) = _
  rw [← map_star, star_eq_conjTranspose, diagonal_conjTranspose]
  simp only [Pi.star_def, Function.comp_def, Complex.star_def, Complex.conj_ofReal]
  rfl

lemma act_mono (h : 0 ≤ A) : Monotone (act h) := by
  intro f g hfg
  rw [← sub_nonneg, ← map_sub]
  have hd : (diagonal (Complex.ofReal ∘ (g - f))).PosSemidef := by
    refine PosSemidef.diagonal (fun i => ?_)
    exact Complex.zero_le_real.mpr (sub_nonneg.mpr (hfg i))
  exact (hd.mul_mul_conjTranspose_same h.posSemidef.isHermitian.eigenvectorUnitary.val).nonneg

/-- The inverse of the regularized matrix in its own eigenbasis. -/
def res (h : 0 ≤ A) (p : ℝ) : Op ι := act h (fun i => rat p (eig h i))

def block (h : 0 ≤ A) (p : ℝ) : Op ι := A * res h p

lemma res_star (h : 0 ≤ A) (p : ℝ) : (res h p)ᴴ = res h p := act_hermitian h _

lemma block_act (h : 0 ≤ A) (p : ℝ) :
    block h p = act h (eig h * fun i => rat p (eig h i)) := by
  rw [map_mul, act_eig]
  rfl

lemma block_star (h : 0 ≤ A) (p : ℝ) : (block h p)ᴴ = block h p := by
  rw [block_act, act_hermitian]


/-- Enumerate all eigenvalues simultaneously. -/
def spectra {T : Type} (D : T → Op ι) (pos : ∀ t, 0 ≤ D t) : T × ι → ℝ :=
  fun ti => eig (pos ti.1) ti.2

section family
variable {T : Type} {D : T → Op ι} {pos : ∀ t, 0 ≤ D t} (Q : Rule (spectra D pos))

theorem block_square (t : T) :
    (∑ j, Q.w j • (block (pos t) (Q.p j) * block (pos t) (Q.p j))) = D t := by
  simp_rw [block_act, ← map_mul, ← map_smul]
  rw [← map_sum]
  refine Eq.trans ?_ (act_eig (pos t))
  apply congrArg (act (pos t))
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  exact Q.square (t, i) (eig_nonneg (pos t) i)

theorem block_price (t : T) :
    (∑ j, Q.w j • (res (pos t) (Q.p j) * (D t - D t * D t) * res (pos t) (Q.p j)))
      ≤ 1 - D t := by
  have mid : D t - D t * D t = act (pos t) (eig (pos t) - eig (pos t) * eig (pos t)) := by
    rw [map_sub, map_mul, act_eig]
  have rhs : 1 - D t = act (pos t) (1 - eig (pos t)) := by rw [map_sub, map_one, act_eig]
  rw [rhs]
  simp_rw [mid, res, ← map_mul, ← map_smul]
  rw [← map_sum]
  apply act_mono
  intro i
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul]
  exact Q.price (t, i) (eig_nonneg (pos t) i)

end family

/-- The inverse exists for every positive node, including for singular effects. -/
def den (A : Op ι) (p : ℝ) : Op ι := (1 - p) • A + p • (1 : Op ι)

lemma den_act (h : 0 ≤ A) (p : ℝ) :
    den A p = act h ((1-p) • eig h + p • (1 : ι → ℝ)) := by
  rw [map_add, map_smul, map_smul, act_eig, map_one]
  rfl

lemma res_den (h : 0 ≤ A) {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) : res h p * den A p = 1 := by
  rw [den_act h, res, ← map_mul]
  refine Eq.trans ?_ (map_one (act h))
  apply congrArg (act h)
  funext i
  simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, rat]
  exact inv_mul_cancel₀ (ne_of_gt (add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr hp.2) (eig_nonneg h i)) hp.1))

lemma den_res (h : 0 ≤ A) {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) : den A p * res h p = 1 := by
  refine Eq.trans ?_ (res_den h hp)
  rw [den_act h, res, ← map_mul, ← map_mul, mul_comm]

lemma res_contract (h : 0 ≤ A) {p : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1) :
    (p • res h p)ᴴ * (p • res h p) ≤ 1 := by
  rw [res, ← map_smul, act_hermitian, ← map_mul]
  refine le_trans ?_ (le_of_eq (map_one (act h)))
  apply act_mono
  intro i
  simp only [Pi.mul_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul, rat]
  have hn := mul_nonneg (sub_nonneg.mpr hp.2) (eig_nonneg h i)
  have hd := add_pos_of_nonneg_of_pos hn hp.1
  have hv : p * ((1 - p) * eig h i + p)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hd]
    exact le_add_of_nonneg_left hn
  exact (mul_le_mul hv hv (mul_nonneg hp.1.le (inv_nonneg.mpr hd.le)) zero_le_one).trans
    (by simp)

#print axioms block_square
#print axioms block_price
#print axioms res_contract

end MIPStar.Connes.Dinur.BridgeLift
