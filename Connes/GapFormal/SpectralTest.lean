import Connes.GapFormal.JointData

/-! Dinur/paper/costweighted.tex eq:bothprice. The scalar functions
of T, defined on the whole closed interval 0 ≤ t ≤ 1+ε. -/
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

section
open Fee

variable [DecidableEq ι]
variable {T U C V N E : Op ι}

section

namespace Fee

/-- Complement of the squared survival factor. -/
def edge (t : ℝ) := 1-(1-t)^2
/-- Denominator of the geometric price. -/
def den (t : ℝ) := 1+d*edge t
/-- Scalar price solving the discounted recurrence for squared survival. -/
def frac (t : ℝ) := (c*t-d*t^2) / den t
/-- Scalar weight for a single survival factor. -/
def weight (t : ℝ) := 1 / (1+d*t)
/-- Price left after subtracting the squared survival contribution. -/
def margin (t : ℝ) := c*t-(1-t)^2*frac t

/-- The excess weight is less than one. -/
lemma eps_lt : ε < 1 := by norm_num [ε,scale,m,chi]

variable {t : ℝ} (h : t ∈ Set.Icc (0:ℝ) (1+ε))
include h

/-- The spectral edge is nonnegative on the allowed interval. -/
lemma edge_nn : 0 ≤ edge t := by
  rw [edge,show 1-(1-t)^2 = t*(2-t) by ring]
  exact mul_nonneg h.1 (by linarith only [h.2,eps_lt])

/-- The geometric price denominator is positive. -/
lemma den_pos' : 0 < den t := by
  have e := mul_nonneg d_pos.le (edge_nn h)
  unfold den; linarith only [e]

/-- The scalar price solves its discounted recurrence. -/
lemma recurrence_p :
    frac t = (1-α)*(s*t) + α*edge t + α*((1-t)*frac t*(1-t)) := by
  have hd := den_pos' h
  have hp : den t*frac t = c*t-d*t^2 := by rw [frac,mul_div_cancel₀ _ hd.ne']
  unfold den c edge at hp
  rw [α,ν,edge]
  have hh := d_pos
  field_simp
  linarith only [hp]

/-- The scalar weight solves its discounted recurrence. -/
lemma recurrence_w :
    weight t = 1-α + α*(weight t*(1-t)) := by
  have hd := d_pos
  have he := h.1
  rw [α,ν,weight]
  field_simp
  ring

end Fee
open BridgeLift Unitary

/-- A scalar upper bound bounds each eigenvalue. -/
lemma eig_ceiling (h : 0 ≤ T) {a : ℝ} (e : T ≤ a • (1 : Op ι)) (i : ι) :
    eig h i ≤ a := by
  have hh : 0 ≤ act h (a • (1 : ι → ℝ) - eig h) := by
    rw [map_sub,map_smul,map_one,act_eig]; exact sub_nonneg.mpr e
  have hd := hh.posSemidef
  change (conjStarAlgAut ℂ _ h.posSemidef.isHermitian.eigenvectorUnitary
    (diagonal (Complex.ofReal ∘ (a • (1 : ι → ℝ) - eig h)))).PosSemidef at hd
  rw [conjStarAlgAut_apply,isUnit_coe.posSemidef_star_right_conjugate_iff,
    posSemidef_diagonal_iff] at hd
  simpa only [Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,sub_nonneg] using
    Complex.zero_le_real.mp (hd i)

namespace Joint
variable (j : Joint T U C V N E)
include j in
/-- The spectrum of the mixed loss lies in the test interval. -/
lemma interval (i : ι) : eig j.tp i ∈ Set.Icc (0:ℝ) (1+ε) :=
  ⟨eig_nonneg j.tp i,eig_ceiling j.tp j.tu i⟩

/-- Apply the scalar weight to the mixed loss. -/
def W := act j.tp (weight ∘ eig j.tp)
/-- Apply the geometric price to the mixed loss. -/
def P := act j.tp (frac ∘ eig j.tp)
/-- Apply the remaining price to the mixed loss. -/
def G := act j.tp (margin ∘ eig j.tp)

/-- The weight operator is Hermitian. -/
lemma W_star : j.Wᴴ = j.W := act_hermitian j.tp _
/-- The price operator is Hermitian. -/
lemma P_star : j.Pᴴ = j.P := act_hermitian j.tp _

end Joint

end

/-! Dinur/paper/costweighted.tex, geometric averages for Y and Y².
Use their two exact fixed point identities in the calculus of T (sec:weighted). -/
section
open BridgeLift

namespace Joint

variable (j : Joint T U C V N E)

/-- Lift the scalar price recurrence to an operator identity. -/
lemma P_eq :
    j.P = (1-α) • (Fee.s • T) + α • (1 - (1-T)^2) + α • ((1-T)*j.P*(1-T)) := by
  let t := eig j.tp
  have he : frac ∘ t =
      (1-α) • (Fee.s • t) + α • (1-(1-t)^2) + α • ((1-t)*(frac ∘ t)*(1-t)) := by
    funext i; exact recurrence_p (j.interval i)
  have e := congrArg (act j.tp) he
  simp only [map_add,map_smul,map_sub,map_one,map_mul,map_pow,t,act_eig] at e
  exact e

/-- Lift the scalar weight recurrence to an operator identity. -/
lemma W_eq : j.W = (1-α) • (1 : Op ι) + α • (j.W*(1-T)) := by
  let t := eig j.tp
  have he : weight ∘ t =
      (1-α) • (1 : ι → ℝ) + α • ((weight ∘ t)*(1-t)) := by
    funext i
    simp only [Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,Pi.mul_apply,
      Pi.sub_apply,Function.comp_apply]
    exact recurrence_w (j.interval i)
  have e := congrArg (act j.tp) he
  simp only [map_add,map_smul,map_sub,map_one,map_mul,t,act_eig] at e
  exact e

/-- Express the remaining price as an operator difference. -/
lemma G_eq : j.G = Fee.c • T - (1-T)*j.P*(1-T) := by
  let t := eig j.tp
  have he : margin ∘ t = Fee.c • t - (1-t)*(frac ∘ t)*(1-t) := by
    funext i
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Pi.one_apply,
      Function.comp_apply,margin]
    ring
  have e := congrArg (act j.tp) he
  simp only [map_smul,map_sub,map_one,map_mul,t,act_eig] at e
  exact e

/-- The survival operator commutes with the weight. -/
lemma W_comm : Commute (1-T) j.W := by
  let t := eig j.tp
  have he := congrArg (act j.tp) (mul_comm (1-t) (weight ∘ t))
  simp only [map_mul,map_sub,map_one,t,act_eig] at he
  exact he

/-- The survival operator commutes with the price. -/
lemma P_comm : Commute (1-T) j.P := by
  let t := eig j.tp
  have he := congrArg (act j.tp) (mul_comm (1-t) (frac ∘ t))
  simp only [map_mul,map_sub,map_one,t,act_eig] at he
  exact he

/-! Dinur/paper/costweighted.tex. Jensen for the geometric
conjugations and their comparison with S = p(T)−N (sec:weighted). -/
section

/-- Bound a sandwich by a convex combination of sandwiches. -/
lemma geom_convex {A : Op ι} (h : 0 ≤ A) (B : Op ι) :
    ((1-α) • (1 : Op ι) + α • B)ᴴ*A*((1-α) • (1 : Op ι) + α • B) ≤
      (1-α) • A + α • (Bᴴ*A*B) := by
  have e := smul_nonneg (mul_nonneg alpha_pos.le (sub_nonneg.mpr alpha_lt.le))
    (sand_nn h (1-B))
  rw [← sub_nonneg]
  convert e using 1
  simp only [conjTranspose_add,conjTranspose_sub,conjTranspose_smul,star_trivial,
    conjTranspose_one,Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]
  module

/-- Conjugate the retained terms by the geometric weight. -/
def saved := j.W * reserve T U * j.W

/-- The conjugated reserve is positive. -/
lemma saved_pos : 0 ≤ j.saved := self_nn j.reserve_pos j.W_star

/-- The conjugated reserve is bounded by one step of its recurrence. -/
lemma saved_step : j.saved ≤ (1-α) • reserve T U + α • ((1-T)*j.saved*(1-T)) := by
  have h := geom_convex j.reserve_pos (j.W*(1-T))
  rw [← j.W_eq,j.W_star,conjTranspose_mul,j.W_star,j.ys] at h
  simp only [saved,Matrix.mul_assoc] at h ⊢
  exact h

/-- The difference between the price and spent effect dominates one recurrence step. -/
lemma shortfall :
    (1-α) • reserve T U + α • ((1-T)*(j.P-N)*(1-T)) ≤ j.P-N := by
  rw [le_sub_iff_add_le]
  refine (add_le_add le_rfl j.recurrence).trans_eq ?_
  conv => rhs; rw [j.P_eq]
  rw [Matrix.mul_sub (1-T) j.P N,Matrix.sub_mul _ _ (1-T),smul_sub,smul_sub]
  abel

include j in
/-- A survival sandwich preserves a nonnegative scalar upper bound. -/
lemma carry (a : ℝ) (ha : 0 ≤ a) {X : Op ι} (h : X ≤ a • (1 : Op ι)) :
    (1-T)*X*(1-T) ≤ a • (1 : Op ι) := by
  have e := HS.push_le h (1-T)
  rw [j.ys,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,← pow_two] at e
  exact e.trans (smul_le_smul_of_nonneg_left j.ysquare ha)

/-- The price minus the spent effect covers the conjugated reserve. -/
theorem save : j.saved ≤ j.P - N := by
  apply sub_nonpos.mp
  apply remove_tail (Y:=(1-T)*(j.saved-(j.P-N))*(1-T)) _
    alpha_pos.le alpha_lt _ (fun r hr h => j.carry r hr h)
  · rw [conjTranspose_sub,conjTranspose_sub,j.P_star,j.np.posSemidef.isHermitian.eq,
      j.saved_pos.posSemidef.isHermitian.eq]
  · refine (sub_le_sub j.saved_step j.shortfall).trans_eq ?_
    rw [Matrix.mul_sub (1-T) j.saved (j.P-N),Matrix.sub_mul _ _ (1-T),smul_sub]
    abel

end

/-! Dinur/paper/costweighted.tex, the second insertion. Keep the
opposite variance, and complete the two squares before eq:bothprice. -/

/-- Fraction of the mixed variance used to complete the squares. -/
def Z (C : Op ι) := (η/2) • C
/-- Apply the geometric weight after the shifted survival operator. -/
def X := j.W*(1-T+Z C)

include j in
/-- The scaled variance is Hermitian. -/
lemma Z_star : (Z C)ᴴ = Z C := by
  rw [Z,conjTranspose_smul,star_trivial,j.cp.posSemidef.isHermitian.eq]

include j in
/-- Combine the two products using commutation with the spent effect. -/
lemma two_Z : N*Z C + Z C*N = η • (N*C) := by
  rw [Z,Matrix.mul_smul,Matrix.smul_mul,j.nc.eq]
  module

/-- Expand the shifted squares and cancel their common terms. -/
lemma split_squares (P Z : Op ι) :
    (T-Z)*N*(T-Z) + (1-T+Z)*(P-N)*(1-T+Z) =
    (1-T)*P*(1-T) + ((1-T)*P*Z + Z*P*(1-T) + Z*P*Z)
      - (1-T)*N*(1-T) + T*N*T - (N*Z+Z*N) := by
  noncomm_ring

/-- Terms left outside the two shifted squares. -/
def initial := j.G + η • C - (1-T)*j.P*Z C - Z C*j.P*(1-T) - Z C*j.P*Z C

/-- Bound the initial terms and the two squares by the available price. -/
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

/-- Use the saved reserve inside the shifted survival sandwich. -/
lemma hold :
    j.Xᴴ * reserve T U * j.X ≤ (1-T+Z C)*(j.P-N)*(1-T+Z C) := by
  have h := HS.push_le j.save (1-T+Z C)
  rw [conjTranspose_add,j.ys,j.Z_star] at h
  rw [X,conjTranspose_mul,j.W_star,conjTranspose_add,j.ys,j.Z_star]
  simpa only [Matrix.mul_assoc,saved] using h

/-- Keep the conjugated reserve after dropping a positive square. -/
theorem advance :
    j.initial + j.Xᴴ * reserve T U * j.X ≤ (Fee.c+2) • T - E := by
  have e := self_nn j.np (show (T-Z C)ᴴ = T-Z C by
    rw [conjTranspose_sub,j.tp.posSemidef.isHermitian.eq,j.Z_star])
  exact (add_le_add le_rfl (j.hold.trans (le_add_of_nonneg_left e))).trans j.first_bound

end Joint
end

/-! The inverse of
e(t) = 1−(1−t)² may take any nonnegative value on its kernel. Choose
100 there so the remaining scalar test also covers arbitrary j at t=0. -/

namespace Fee
/-- Invert the spectral edge and choose the finite value 100 on its kernel. -/
def cap (t : ℝ) := if t = 0 then 100 else (edge t)⁻¹
/-- Coefficient charged for the inverse edge term. -/
def rateZ := 4*(η-g)/η^2

/-- The edge is positive away from zero in the test interval. -/
lemma edge_pos {t : ℝ} (h : t ∈ Set.Icc (0:ℝ) (1+ε)) (hn : t ≠ 0) : 0 < edge t := by
  rw [edge,show 1-(1-t)^2 = t*(2-t) by ring]
  exact mul_pos (lt_of_le_of_ne h.1 (Ne.symm hn)) (by linarith only [h.2,eps_lt])

/-- The chosen inverse satisfies the edge inequality also at zero. -/
lemma cap_ok {t : ℝ} (h : t ∈ Set.Icc (0:ℝ) (1+ε)) :
    cap t*edge t*cap t ≤ cap t := by
  by_cases e : t = 0
  · subst t; norm_num [cap,edge]
  rw [cap,if_neg e,inv_mul_cancel₀ (edge_pos h e).ne',one_mul]

/-- The inverse edge coefficient is nonnegative. -/
lemma rateZ_nn : 0 ≤ rateZ := by norm_num [rateZ,η,g]
/-- The reserved credit is at most the allowed fraction. -/
lemma gap_nn : 0 ≤ η-g := by norm_num [η,g]
end Fee

/-- Absorb a sandwich by a positive operator under the stated bound. -/
lemma absorb {B : Op ι} (h : 0 ≤ C) (g : Bᴴ = B) (e : B*C*B ≤ B) :
    C*B*C ≤ C := by
  have a := sand_nn h (1-B*C)
  have b := HS.push_le e C
  rw [h.posSemidef.isHermitian.eq] at b
  rw [conjTranspose_sub,conjTranspose_mul,g,h.posSemidef.isHermitian.eq,conjTranspose_one] at a
  rw [← sub_nonneg]
  convert add_nonneg a (sub_nonneg.mpr b) using 1
  noncomm_ring

namespace Joint
open BridgeLift
variable (j : Joint T U C V N E)

/-- Apply the extended edge inverse to the mixed loss. -/
def capOp := act j.tp (cap ∘ eig j.tp)

/-- The extended inverse is Hermitian. -/
lemma cap_star : j.capOpᴴ = j.capOp := act_hermitian j.tp _

/-- The extended edge inverse satisfies the operator edge inequality. -/
lemma cap_edge :
    j.capOp*(1-(1-T)^2)*j.capOp ≤ j.capOp := by
  let t := eig j.tp
  have h : (cap ∘ t)*(1-(1-t)^2)*(cap ∘ t) ≤ cap ∘ t :=
    fun i => cap_ok (j.interval i)
  have e := act_mono j.tp h
  simp only [map_mul,map_sub,map_one,map_pow,t,act_eig] at e
  exact e

/-- The variance sandwich by the extended inverse is bounded by the variance. -/
lemma cap_C : C*j.capOp*C ≤ C := by
  have e := HS.push_le j.upper j.capOp
  rw [j.cap_star] at e
  exact absorb j.cp j.cap_star (e.trans j.cap_edge)

/-- Pay for the inverse edge term from the unused variance. -/
theorem pay_cap : rateZ • (Z C*j.capOp*Z C) ≤ (η-g) • C := by
  simp only [Z,Matrix.mul_smul,Matrix.smul_mul,smul_smul]
  rw [show rateZ * (η/2*(η/2)) = η-g by norm_num [rateZ,η,g]]
  exact smul_le_smul_of_nonneg_left j.cap_C Fee.gap_nn

end Joint

end

/-! Real spectral coordinates
of the vectors ξ, Zξ, Ux, Uδ. The Schur numerator is scaled by the
positive determinant and the two positive spectral denominators. -/
namespace Fee

/-- Leading entry of the auxiliary quadratic form. -/
def A₀ := s*m-r
/-- First diagonal entry of the completed quadratic form. -/
def h₁ := A₀ + K₀*m^2+ℓ
/-- Off-diagonal entry of the completed quadratic form. -/
def h₂ := b₀ + ℓ
/-- Second diagonal entry of the completed quadratic form. -/
def h₃ := d₀ + ℓ
/-- Determinant used in the Schur complement. -/
def determinant := h₁*h₃-h₂^2
/-- Denominator of the single survival weight. -/
def shift (t : ℝ) := 1+d*t
/-- Numerator of the scalar price. -/
def polyP (t : ℝ) := c*t-d*t^2
/-- Coordinate after the shifted survival operator. -/
def mulX (t i j : ℝ) := (1-t)*i+j
/-- Coordinate after also applying the geometric weight. -/
def eigenX (t i j : ℝ) := weight t*mulX t i j

variable (t i j a b : ℝ)

/-- Scalar test on one real component in a spectral direction. -/
def test :=
  let x := eigenX t i j
  let y := i-x
  margin t*i^2 - 2*(1-t)*frac t*i*j - frac t*j^2 + rateZ*cap t*j^2 +
    A₀*a^2 + 2*b₀*a*b + d₀*b^2 - 2*(r+b₀)*a*y - (r+d₀)*b*y +
    K₀*(t*x-m*a)^2 + ℓ*(t*i-a-b)^2

/-- First scaled coordinate of the linear term in the Schur complement. -/
def u₁ :=
  (r+b₀)*(shift t*i-mulX t i j) + K₀*m*t*mulX t i j + ℓ*t*i*shift t
/-- Second scaled coordinate of the linear term in the Schur complement. -/
def u₂ := (r+d₀)*(shift t*i-mulX t i j)/2 + ℓ*t*i*shift t

/-- Part independent of the two auxiliary coordinates after clearing denominators. -/
def fixed :=
  ((c*t*den t-(1-t)^2*polyP t)*i^2 - 2*(1-t)*polyP t*i*j - polyP t*j^2)*(shift t)^2 +
    den t*(K₀*(t*mulX t i j)^2 + ℓ*(t*i*shift t)^2)

/-- Multiply by det(H), (1+de) and (1+dt)², leaving out the cap. -/
def cleared := fixed t i j*determinant -
  den t*(h₃*(u₁ t i j)^2-2*h₂*u₁ t i j*u₂ t i j+h₁*(u₂ t i j)^2)

/-- Cleared coefficient of the inverse edge contribution. -/
def extra := den t*(shift t)^2*determinant*rateZ

/-- Check positivity of the auxiliary two by two matrix. -/
lemma ab_ok : 0 < A₀ ∧ 0 < d₀ ∧ b₀^2 < A₀*d₀ := by
  norm_num [A₀,d₀,b₀,s,r,m,scale,numerator,Scan.denominator,chi,Prism.factor]

/-- Check positivity of the completed two by two matrix. -/
lemma hh_ok : 0 < h₁ ∧ 0 < h₃ ∧ 0 < determinant := by
  norm_num [determinant,h₁,h₂,h₃,ℓ,A₀,d₀,b₀,s,K₀,r,m,g,scale,numerator,
    Scan.denominator,chi,Prism.factor]

/-- The single survival denominator is positive. -/
lemma shift_pos (h : 0 ≤ t) : 0 < shift t := by
  unfold shift
  exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg d_pos.le h)

end Fee

end Channel
end MIPStar.GapFormal.ScalePrice
