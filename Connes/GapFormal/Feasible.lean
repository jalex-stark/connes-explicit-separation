import Connes.GapFormal.ScalarDual
import Connes.GapFormal.Variance
import Connes.Dinur.BridgeWalsh.Norm
import Connes.Dinur.BridgeLift.Spectral
import Connes.Dinur.BridgeJoin.Pair

/-! Dinur/paper/costmoving.tex, eq:ext and eq:displace in diagonal coordinates.
Use the scalar estimate once for each real and imaginary component. -/
noncomputable section
namespace MIPStar.GapFormal.Moving

section
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin Connes.Dinur.BridgeWalsh
open Finset Matrix
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1300000

variable {t k c : ℝ} {ι : Type} [Fintype ι]

/-- Dual vectors have images u and v under the regularized mean projections. -/
def Feasible (P Q : Op ι) (t k c : ℝ) (u v a b C : ι → ℂ) : Prop :=
  2*t*ip (u-P *ᵥ C) (v-Q *ᵥ C) + (N₂ C - ip (P *ᵥ C) (Q *ᵥ C)) ≤
      k*(ip u (a-Q *ᵥ a) + ip v (b-P *ᵥ b)) ∧
    N₂ (C-(1/2:ℝ) • (u+v)) ≤
      c*((ip u a + ip v b)/2 - N₂ ((1/2:ℝ) • (u+v)))

/-- Expand the real inner product in real and imaginary coordinates. -/
lemma real_pair (x y : ι → ℂ) :
    ip x y = ∑ i, ((x i).re*(y i).re + (x i).im*(y i).im) := by
  simp only [ip,dotProduct,Complex.re_sum,Pi.star_apply,Complex.star_def,
    Complex.mul_re,Complex.conj_re,Complex.conj_im,neg_mul,sub_neg_eq_add]

/-- Scale each complex coordinate by its own real multiplier. -/
def byCoord (p : ι → ℝ) (x : ι → ℂ) (i : ι) := p i • x i

omit [Fintype ι] in
/-- Coordinate scaling acts separately on the two real parts. -/
lemma coord_apply (p : ι → ℝ) (x : ι → ℂ) (i : ι) :
    (byCoord p x i).re = p i * (x i).re ∧ (byCoord p x i).im = p i * (x i).im := by
  simp [byCoord,Complex.real_smul]

/-- Choose a common complex center by applying the scalar inequalities in every real coordinate. -/
lemma Scalar.arrays (h : Scalar t k c)
    (p q : ι → ℝ) (hp : ∀ i, p i ∈ Set.Ioc (0:ℝ) 1)
    (hq : ∀ i, q i ∈ Set.Ioc (0:ℝ) 1) (a b : ι → ℂ) :
    let u := byCoord p a
    let v := byCoord q b
    ∃ C : ι → ℂ,
      2*t*ip (u-byCoord p C) (v-byCoord q C) + (N₂ C - ip (byCoord p C) (byCoord q C)) ≤
        k*(ip u (a-byCoord q a) + ip v (b-byCoord p b)) ∧
      N₂ (C-(1/2:ℝ) • (u+v)) ≤
        c*((ip u a + ip v b)/2 - N₂ ((1/2:ℝ) • (u+v))) := by
  have hr (i : ι) (x y : ℝ) : ∃ C : ℝ,
      2*t*(p i*x-p i*C)*(q i*y-q i*C)+(C^2-p i*C*(q i*C)) ≤
        k*(p i*x*(x-q i*x)+q i*y*(y-p i*y)) ∧
      (C-(1/2)*(p i*x+q i*y))^2 ≤
        c*((p i*x*x+q i*y*y)/2-((1/2)*(p i*x+q i*y))^2) := by
    obtain ⟨C,h₁,h₂⟩ := h (p i) (q i) (hp i).1 (hp i).2 (hq i).1 (hq i).2
      (p i*x) (q i*y)
    have ha := (hp i).1
    have hb := (hq i).1
    have e (r w : ℝ) (hw : 0 < w) (a : ℝ) : r/w*(w*a)^2 = r*w*a^2 := by field_simp
    have f (w : ℝ) (hw : 0 < w) (a : ℝ) : (w*a)^2/w = w*a^2 := by field_simp
    rw [e _ _ ha,e _ _ hb] at h₁
    rw [f _ ha,f _ hb] at h₂
    exact ⟨C,by linarith only [h₁],by linarith only [h₂]⟩
  choose R r₁ r₂ using fun i => hr i (a i).re (b i).re
  choose I i₁ i₂ using fun i => hr i (a i).im (b i).im
  refine ⟨fun i => ⟨R i,I i⟩,?_,?_⟩
  · simp only [real_pair,sq_coords,Pi.sub_apply,Complex.sub_re,Complex.sub_im,
      (coord_apply ..).1,(coord_apply ..).2,Finset.mul_sum,← sum_sub_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    linarith only [r₁ i,i₁ i]
  · simp only [real_pair,sq_coords,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,
      Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.real_smul,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,(coord_apply ..).1,(coord_apply ..).2,Finset.mul_sum,
      ← sum_add_distrib,Finset.sum_div,← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    linarith only [r₂ i,i₂ i]

end

/-! Dinur/paper/costmoving.tex, joint spectrum of p' and q'. Only the
two marginal means are diagonalized. The individual PVMs can differ (sec:moving). -/
section
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeLift Matrix Unitary
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Regularize the mean by s times the identity before inverting. -/
def smooth (s : ℝ) (P : Op ι) := (1+s)⁻¹ • (P + s • 1)

/-- A diagonal representation in the unit interval with no zero entry. -/
structure Frame (P : Op ι) where
  U : Op ι
  p : ι → ℝ
  unit : Uᴴ * U = 1
  complete : U * Uᴴ = 1
  bound : ∀ i, p i ∈ Set.Ioc (0:ℝ) 1
  rep : P*U = U * diagonal (Complex.ofReal ∘ p)

variable {P : Op ι} {Q : Op κ}

/-- Each eigenvalue of the averaged effect is at most one. -/
private lemma eig_upper (ha : 0 ≤ P) (hu : P ≤ 1) (i : ι) : eig ha i ≤ 1 := by
  have hh : 0 ≤ act ha (1-eig ha) := by rw [map_sub,map_one,act_eig]; exact sub_nonneg.mpr hu
  have hd := hh.posSemidef
  change (conjStarAlgAut ℂ _ ha.posSemidef.isHermitian.eigenvectorUnitary
    (diagonal (Complex.ofReal ∘ (1-eig ha)))).PosSemidef at hd
  rw [conjStarAlgAut_apply,isUnit_coe.posSemidef_star_right_conjugate_iff,
    posSemidef_diagonal_iff] at hd
  exact sub_nonneg.mp (Complex.zero_le_real.mp (hd i))

/-- A smoothed positive contraction has a spectral frame. -/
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

/-- Tensor two spectral frames using products of their eigenvalues. -/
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

/-- Keep the basis and replace every eigenvalue by one. -/
def Frame.flat (L : Frame P) : Frame (1 : Op ι) where
  U := L.U
  p _ := 1
  unit := L.unit
  complete := L.complete
  bound _ := ⟨zero_lt_one,le_rfl⟩
  rep := by simp only [Function.comp_def,Complex.ofReal_one,diagonal_one,
    Matrix.one_mul,Matrix.mul_one]

/-- The frame intertwines the operator and coordinate multiplication. -/
lemma Frame.maps (L : Frame P) (x : ι → ℂ) :
    P *ᵥ (L.U *ᵥ x) = L.U *ᵥ byCoord L.p x := by
  rw [mulVec_mulVec,L.rep,← mulVec_mulVec]
  congr 1
  funext i
  rw [mulVec_diagonal]
  simp [byCoord,Complex.real_smul]

omit [Fintype ι] [Fintype κ] in
/-- Smoothing a left operator commutes with adjoining a right identity. -/
lemma smooth_left (P : Op ι) (s : ℝ) :
    smooth s (P ⊗ₖ (1 : Op κ)) = smooth s P ⊗ₖ (1 : Op κ) := by
  simp only [smooth,smul_kronecker,add_kronecker,one_kronecker_one]

omit [Fintype ι] [Fintype κ] in
/-- Smoothing a right operator commutes with adjoining a left identity. -/
lemma smooth_right (Q : Op κ) (s : ℝ) :
    smooth s ((1 : Op ι) ⊗ₖ Q) = (1 : Op ι) ⊗ₖ smooth s Q := by
  simp only [smooth,kronecker_smul,kronecker_add,one_kronecker_one]

end

/-! Dinur/paper/costmoving.tex, eq:ext and eq:displace on the whole
bipartite vector. The two dual vectors absorb the positive shifted inverses. -/
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin Connes.Dinur.BridgeWalsh
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1000000

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {P Q : Op ι} {t k c s : ℝ}

/-- Invert the strictly positive diagonal weights in the spectral frame. -/
lemma Frame.preimage (L : Frame P) (u : ι → ℂ) :
    ∃ a : ι → ℂ, L.U *ᵥ byCoord L.p a = u := by
  refine ⟨fun i => (L.p i)⁻¹ • (L.Uᴴ *ᵥ u) i,?_⟩
  have e : byCoord L.p (fun i => (L.p i)⁻¹ • (L.Uᴴ *ᵥ u) i) = L.Uᴴ *ᵥ u := by
    funext i
    exact smul_inv_smul₀ (L.bound i).1.ne' _
  rw [e,mulVec_mulVec,L.complete,one_mulVec]

/-- The frame's unitary change of basis preserves real inner products. -/
lemma Frame.ip (L : Frame P) (x y : ι → ℂ) :
    ip (L.U *ᵥ x) (L.U *ᵥ y) = ip x y := by
  rw [ip_adj,mulVec_mulVec,L.unit,one_mulVec]

/-- Simultaneous diagonal representation suffices for the transfer. -/
theorem Scalar.lift (h : Scalar t k c) (L : Frame P) (R : Frame Q) (e : R.U = L.U)
    (u v : ι → ℂ) :
    ∃ a b C, P *ᵥ a = u ∧ Q *ᵥ b = v ∧ Feasible P Q t k c u v a b C := by
  obtain ⟨a,ha⟩ := L.preimage u
  obtain ⟨b,hb⟩ := R.preimage v
  rw [e] at hb
  obtain ⟨C,hC⟩ := h.arrays L.p R.p L.bound R.bound a b
  have r := R.maps
  rw [e] at r
  refine ⟨L.U *ᵥ a,L.U *ᵥ b,L.U *ᵥ C,(L.maps a).trans ha,(r b).trans hb,?_⟩
  rw [← ha,← hb]
  simp only [Feasible,L.maps,r,← Matrix.mulVec_sub,← Matrix.mulVec_add,
    ← Matrix.mulVec_smul,L.ip,sq_unit L.unit]
  exact hC

/-- The shifted local means have a common basis, with no nondegeneracy assumption on either
unshifted mean. -/
theorem Scalar.product (h : Scalar t k c) {A : Op ι} {B : Op κ}
    (ha : 0 ≤ A) (hu : A ≤ 1) (hb : 0 ≤ B) (hv : B ≤ 1) (hs : 0 < s)
    (u v : ι × κ → ℂ) :
    let L := smooth s (A ⊗ₖ (1 : Op κ))
    let R := smooth s ((1 : Op ι) ⊗ₖ B)
    ∃ a b C, L *ᵥ a = u ∧ R *ᵥ b = v ∧ Feasible L R t k c u v a b C := by
  obtain ⟨P⟩ := frame ha hu hs
  obtain ⟨Q⟩ := frame hb hv hs
  dsimp only
  rw [smooth_left,smooth_right]
  exact h.lift (P.tensor Q.flat) (P.flat.tensor Q) rfl u v

end MIPStar.GapFormal.Moving
