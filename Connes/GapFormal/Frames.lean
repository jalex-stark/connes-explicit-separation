import Connes.GapFormal.Coordinate

/-! Dinur/paper/costmoving.tex, joint spectrum of p' and q'. Only the
two marginal means are diagonalized. The individual PVMs can differ. -/
noncomputable section
namespace MIPStar.GapFormal.Moving
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeLift Matrix Unitary
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Regularize the mean by s times the identity before inverting (sec:moving). -/
def smooth (s : ℝ) (P : Op ι) := (1+s)⁻¹ • (P + s • 1)

/-- A diagonal representation in the unit interval with no zero entry (sec:moving). -/
structure Frame (P : Op ι) where
  U : Op ι
  p : ι → ℝ
  unit : Uᴴ * U = 1
  complete : U * Uᴴ = 1
  bound : ∀ i, p i ∈ Set.Ioc (0:ℝ) 1
  rep : P*U = U * diagonal (Complex.ofReal ∘ p)

variable {P : Op ι} {Q : Op κ}

/-- Each eigenvalue of the averaged effect is at most one (sec:moving). -/
private lemma eig_upper (ha : 0 ≤ P) (hu : P ≤ 1) (i : ι) : eig ha i ≤ 1 := by
  have hh : 0 ≤ act ha (1-eig ha) := by rw [map_sub,map_one,act_eig]; exact sub_nonneg.mpr hu
  have hd := hh.posSemidef
  change (conjStarAlgAut ℂ _ ha.posSemidef.isHermitian.eigenvectorUnitary
    (diagonal (Complex.ofReal ∘ (1-eig ha)))).PosSemidef at hd
  rw [conjStarAlgAut_apply,isUnit_coe.posSemidef_star_right_conjugate_iff,
    posSemidef_diagonal_iff] at hd
  exact sub_nonneg.mp (Complex.zero_le_real.mp (hd i))

/-- A smoothed positive contraction has a spectral frame (sec:moving). -/
theorem frame (hP : 0 ≤ P) (hP' : P ≤ 1) {s : ℝ} (hs : 0 < s) :
    Nonempty (Frame (smooth s P)) := by
  let U := hP.posSemidef.isHermitian.eigenvectorUnitary
  let p := (1+s)⁻¹ • (eig hP + s • (1 : ι → ℝ))
  refine ⟨⟨U.val,p,U.property.1,U.property.2,?_,?_⟩⟩
  · intro i
    change 0 < (1+s)⁻¹ * (eig hP i + s*1) ∧ (1+s)⁻¹ * (eig hP i + s*1) ≤ 1
    have hn := eig_nonneg hP i
    have hu := eig_upper hP hP' i
    rw [inv_mul_le_iff₀ (by positivity : 0 < 1+s)]
    exact ⟨by positivity,by linarith⟩
  · have e : act hP p = smooth s P := by
      unfold p smooth
      rw [map_smul,map_add,map_smul,map_one,act_eig]
    rw [← e]
    change (conjStarAlgAut ℂ _ U (diagonal (Complex.ofReal ∘ p)))*U.val = _
    rw [conjStarAlgAut_apply,Matrix.mul_assoc,
      Unitary.coe_star_mul_self,Matrix.mul_one]

/-- Tensor two spectral frames using products of their eigenvalues (sec:moving). -/
def Frame.tensor (L : Frame P) (R : Frame Q) : Frame (P ⊗ₖ Q) where
  U := L.U ⊗ₖ R.U
  p z := L.p z.1 * R.p z.2
  unit := by rw [conjTranspose_kronecker,← mul_kronecker_mul,L.unit,R.unit,one_kronecker_one]
  complete := by
    rw [conjTranspose_kronecker,← mul_kronecker_mul,L.complete,R.complete,one_kronecker_one]
  bound z := ⟨mul_pos (L.bound _).1 (R.bound _).1,
    mul_le_one₀ (L.bound _).2 (R.bound _).1.le (R.bound _).2⟩
  rep := by
    rw [← mul_kronecker_mul,L.rep,R.rep,mul_kronecker_mul,diagonal_kronecker_diagonal]
    simp only [Function.comp_def,Complex.ofReal_mul]

/-- Keep the basis and replace every eigenvalue by one (sec:moving). -/
def Frame.flat (L : Frame P) : Frame (1 : Op ι) where
  U := L.U
  p _ := 1
  unit := L.unit
  complete := L.complete
  bound _ := ⟨zero_lt_one,le_rfl⟩
  rep := by simp only [Function.comp_def,Complex.ofReal_one,diagonal_one,
    Matrix.one_mul,Matrix.mul_one]

/-- The frame intertwines the operator and coordinate multiplication (sec:moving). -/
lemma Frame.maps (L : Frame P) (x : ι → ℂ) :
    P *ᵥ (L.U *ᵥ x) = L.U *ᵥ byCoord L.p x := by
  rw [mulVec_mulVec,L.rep,← mulVec_mulVec]
  congr 1
  funext i
  rw [mulVec_diagonal]
  simp [byCoord,Complex.real_smul]

omit [Fintype ι] [Fintype κ] in
/-- Smoothing a left operator commutes with adjoining a right identity (sec:moving). -/
lemma smooth_left (P : Op ι) (s : ℝ) :
    smooth s (P ⊗ₖ (1 : Op κ)) = smooth s P ⊗ₖ (1 : Op κ) := by
  simp only [smooth,smul_kronecker,add_kronecker,one_kronecker_one]

omit [Fintype ι] [Fintype κ] in
/-- Smoothing a right operator commutes with adjoining a left identity (sec:moving). -/
lemma smooth_right (Q : Op κ) (s : ℝ) :
    smooth s ((1 : Op ι) ⊗ₖ Q) = (1 : Op ι) ⊗ₖ smooth s Q := by
  simp only [smooth,kronecker_smul,kronecker_add,one_kronecker_one]

#print axioms frame
#print axioms Frame.tensor
#print axioms Frame.maps
end MIPStar.GapFormal.Moving
