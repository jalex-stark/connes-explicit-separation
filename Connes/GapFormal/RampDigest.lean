import Connes.GapFormal.RampBounds
import Connes.GapFormal.ScaleCertificate
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Dinur/paper/costscaleprice.tex eq:scalederivative. Trace derivative
for powers of a differentiable path of matrices. -/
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

section

/-- Real part of trace as a continuous functional. -/
def traceC : Op ι →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (⟨⟨tr,tr_add⟩,tr_smul⟩ : Op ι →ₗ[ℝ] ℝ)

omit [DecidableEq ι] in
/-- Pass a right derivative through the real trace. -/
lemma trace_d (h : HasDerivWithinAt G V (Ioi u) u) :
    HasDerivWithinAt (fun z => tr (G z)) (tr V) (Ioi u) u :=
  (traceC (ι := ι)).hasFDerivAt.comp_hasDerivWithinAt u h

/-- Cyclicity identifies the terms of the differentiated matrix power under the trace. -/
lemma trace_cycle_sum (X V : Op ι) (n : ℕ) :
    tr (∑ i ∈ range (n+1), X^(n-i)*V*X^i) = (n+1:ℕ)*tr (X^n*V) := by
  rw [tr_sum]
  calc
    _ = ∑ _i ∈ range (n+1), tr (X^n*V) := by
      apply sum_congr rfl
      intro i hi
      rw [cycle,← pow_add,Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp hi))]
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

/-- Differentiate the trace of a matrix power along the path. -/
lemma trace_pow (h : HasDerivWithinAt G V (Ioi u) u) (n : ℕ) :
    HasDerivWithinAt (fun z => tr (G z ^ (n+1)))
      ((n+1:ℕ)*tr (G u ^ n * V)) (Ioi u) u :=
  (trace_d (h.fun_pow' (n+1))).congr_deriv (trace_cycle_sum ..)

end

/-! Polynomial approximation from below in eq:scalederivative. -/
variable (h : ∀ z, 0 ≤ G z) {p q : ℝ → ℝ}

section

/-- Evaluate a polynomial with one extra monomial by functional calculus. -/
lemma fc_cons {X : Op ι} (a : 0 ≤ X) (p : ℝ → ℝ) (c : ℝ) (n : ℕ) :
    fc a (fun x => c*x^n+p x) = c • X^n + fc a p := by
  have e : (fun x => c*x^n+p x) = c • (id : ℝ → ℝ)^n+p := rfl
  rw [e,map_add,map_smul,map_pow,fc_id]

/-- The zero polynomial gives the zero operator. -/
lemma fc_zero {X : Op ι} (a : 0 ≤ X) : fc a (fun _ => 0) = 0 := map_zero _

/-- Differentiate the trace of the polynomial primitive along the path. -/
lemma poly_diff (d : HasDerivWithinAt G V (Ioi u) u) (r : Primitive p q) :
    HasDerivWithinAt (fun z => tr (fc (h z) p)) (tr (fc (h u) q * V)) (Ioi u) u := by
  induction r with
  | nil =>
    simp only [fc_zero,zero_mul,show tr (0:Op ι) = 0 by simp [tr]]
    exact hasDerivWithinAt_const ..
  | cons n c _ ih =>
    simp_rw [fc_cons,tr_add,tr_smul,add_mul,smul_mul_assoc,tr_add,tr_smul]
    exact (((trace_pow d n).const_mul c).add ih).congr_deriv (by ring)

omit [DecidableEq ι] in
/-- The trace of a continuous matrix path is continuous. -/
lemma continuous_tr (c : Continuous G) : Continuous (fun z => tr (G z)) :=
  (traceC (ι := ι)).continuous.comp c

/-- The weighted polynomial trace is continuous including the endpoints. -/
lemma poly_cont (c : Continuous G) (m : Continuous (fun z => radius z • G z))
    (r : Primitive p q) : Continuous (fun z => radius z * tr (fc (h z) p)) := by
  induction r with
  | nil =>
    simp only [fc_zero,show tr (0:Op ι) = 0 by simp [tr],mul_zero,continuous_const]
  | cons n a _ ih =>
    simp_rw [fc_cons,tr_add,tr_smul,mul_add]
    apply Continuous.add _ ih
    have l := continuous_tr (m.mul (c.pow n))
    simp_rw [mul_left_comm (radius _) a,← tr_smul (radius _),pow_succ',← smul_mul_assoc]
    exact continuous_const.mul l

end

/-! Spectral comparison in costscaleprice.tex at an individual scale (sec:scaleprice). -/
section

/-- The price in terms of the linear and quadratic traces of the cutoff. -/
def score (X : Op ι) :=
  (gain-123/100)*(1-powerRatio)*tr X + (123/100)*(1-1/t)*tr (X^2)

/-- The retained penalty in the trace of the averaged cutoff. -/
def reward {X : Op ι} (a : 0 ≤ X) := tr (fc a (retained ∘ affine))

variable {X Y : Op ι} (a : 0 ≤ X)

/-- Express the quadratic score as a spectral trace. -/
lemma quad_trace : tr (fc a Penalty.quadratic) = score X := by
  have l : Penalty.quadratic = ((gain-123/100)*(1-powerRatio)) • (id : ℝ → ℝ) +
      ((123/100)*(1-1/t)) • (id : ℝ → ℝ)^2 := rfl
  rw [l,map_add,map_smul,map_smul,map_pow,fc_id,tr_add,tr_smul,tr_smul,score]

/-- Apply the scalar certificate to the spectrum at a single scale. -/
lemma compare (c : Certificate p q) (b : X ≤ 1) (d : 0 ≤ Y) :
    score X - reward a ≤ powerRatio*tr (fc a p) - tr (fc a q * (X-Y)) := by
  have o : 0 ≤ fc a q := by
    rw [← map_zero (fc a)]
    exact fc_le a fun i => c.pos _ (eig_nonneg a i) (spectrum_upper a b i)
  have e : fc a (q*id - powerRatio • p + Penalty.quadratic) ≤ fc a (retained ∘ affine) := by
    apply fc_le a
    intro i
    change q (eig a i) * eig a i - powerRatio * p (eig a i) + _ ≤ _
    rw [mul_comm]
    exact c.compare _ (eig_nonneg a i) (spectrum_upper a b i)
  have l := HS.mono e
  rw [map_add,map_sub,map_mul,map_smul,fc_id,tr_add,tr_sub,tr_smul,quad_trace] at l
  rw [reward,Matrix.mul_sub,tr_sub]
  linarith only [l,HS.positive_pair o d]

end

/-! Integrating factor in Dinur/paper/costscaleprice.tex eq:scalederivative. -/

/-- Boundary term given by the weighted trace of the primitive. -/
def boundary (p : ℝ → ℝ) (u : ℝ) :=
  -powerRatio * (radius u * tr (fc (h u) p))

/-- Derivative expression with the hard cutoff correction. -/
def slope (q p : ℝ → ℝ) (Z : ℝ → Op ι) (u : ℝ) :=
  volumeWeight u * (powerRatio*tr (fc (h u) p) - tr (fc (h u) q * (G u-Z u)))

/-- The boundary term is continuous. -/
lemma boundary_cont (c : Continuous G) (m : Continuous (fun z => radius z • G z))
    (r : Primitive p q) : Continuous (boundary h p) :=
  continuous_const.mul (poly_cont h c m r)

/-- The weighted primitive contributes no net endpoint term. -/
lemma boundary_zero (p : ℝ → ℝ) : boundary h p 1 - boundary h p 0 = 0 := by
  simp [boundary,radius]

/-- Differentiate the boundary term on the interior of the scale interval. -/
lemma boundary_diff (Z : ℝ → Op ι) (d : HasDerivWithinAt G
    (speed u • (G u - Z u)) (Ioi u) u) (a : 0 < u) (b : u < 1)
    (r : Primitive p q) :
    HasDerivWithinAt (boundary h p) (slope h q p Z u) (Ioi u) u := by
  apply (((dr a).hasDerivWithinAt.mul (poly_diff h d r)).const_mul
    (-powerRatio)).congr_deriv
  simp only [slope,Matrix.mul_smul,tr_smul]
  rw [show powerRatio = 5/37 by norm_num [powerRatio,t]]
  linear_combination (-5/37) * tr (fc (h u) q * (G u - Z u)) * rs a b

/-! costscaleprice.tex eq:scalederivative, integrated trace gain relative
to a continuous weighted majorant of the retained penalty. -/
open intervalIntegral

/-- The averaged cutoff path on [0,1], with Z the averaged spectral indicator. Neither a
continuous eigenbasis nor a commuting path is needed. -/
structure Path (G Z : ℝ → Op ι) : Prop where
  cont : Continuous G
  weighted : Continuous (fun u => volumeWeight u • G u)
  radial : Continuous (fun u => radius u • G u)
  pos : ∀ u, 0 ≤ G u
  le : ∀ u, 0 ≤ u → G u ≤ 1
  hard : ∀ u, 0 ≤ Z u
  deriv : ∀ u ∈ Ioo (0:ℝ) 1,
    HasDerivWithinAt G (speed u • (G u - Z u)) (Ioi u) u

/-- Integrate the trace comparison for the cutoff using right derivatives at the knots. -/
theorem integrate {Z : ℝ → Op ι} (m : Path G Z) (φ : ℝ → ℝ)
    (c : Continuous (fun u => volumeWeight u * φ u))
    (r : ∀ u ∈ Ioo (0:ℝ) 1, φ u ≤ score (G u) - reward (m.pos u)) :
    (∫ u in (0:ℝ)..1, volumeWeight u * φ u) ≤ 0 := by
  have k := scale_certificate
  have d := boundary_cont m.pos m.cont m.radial k.poly
  apply le_trans _ (boundary_zero m.pos prim).le
  refine integral_le_sub_of_hasDeriv_right_of_le zero_le_one d.continuousOn
    (fun x hx => boundary_diff m.pos Z (m.deriv x hx) hx.1 hx.2 k.poly)
    c.continuousOn.integrableOn_Icc ?_
  intro u hu
  exact mul_le_mul_of_nonneg_left ((r u hu).trans
    (compare (m.pos u) k (m.le u hu.1.le) (m.hard u)))
    (weight_nn (Ioo_subset_Icc_self hu))

end Ramp
end Grove
end MIPStar.GapFormal.ScalePrice

/-! costscaleprice.tex, sec:scaleprice. Exact simultaneous integration at finitely many
eigenvalues, in coordinates s=((1-u)/u)^5. The weights include the Jacobian. -/
namespace MIPStar.GapFormal.ScalePrice.Grove.Ramp
open Real Set Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 1200000

variable {x y u : ℝ}
open Bill Connes.Dinur.BridgeLift

variable {I : Type}

/-- Nonnegative fifth root used for the bounded parametrization. -/
def root (x : ℝ) := x ^ (((5:ℕ):ℝ)⁻¹)
/-- Clipped power at the fifth root of an eigenvalue. -/
def cut (x u : ℝ) := wave (root x) u

/-- The chosen fifth root is nonnegative. -/
lemma root_pos (h : 0 ≤ x) : 0 ≤ root x := Real.rpow_nonneg h _

/-- Taking its fifth power recovers the eigenvalue. -/
lemma fifth (h : 0 ≤ x) : root x ^ 5 = x :=
  Real.rpow_inv_natCast_pow h (by decide)

/-- Its tenth power gives the squared eigenvalue. -/
lemma tenth (h : 0 ≤ x) : root x ^ 10 = x^2 := by
  rw [show 10 = 5*2 by decide,pow_mul,fifth h]

/-- One quadrature rule for a complete signed cost and all scalar moments. -/
structure Grid where
  n : ℕ
  node : Fin n → ℝ
  w : Fin n → ℝ
  inside : ∀ j, node j ∈ Icc (0:ℝ) 1
  pos : ∀ j, 0 ≤ w j

/-- Evaluate a scalar function with the finite quadrature rule. -/
def Grid.avg (Q : Grid) (f : ℝ → ℝ) := ∑ j, Q.w j * f (Q.node j)

/-- Moment requirements for one common rule on the entire spectrum. -/
structure Fits (Q : Grid) (s : I → ℝ) : Prop where
  pos : ∀ i, 0 ≤ s i
  mass : ∀ i, Q.avg (cut (s i)) = 37/32 * (s i)^2
  joint : ∀ i j, Q.avg (fun u => cut (s i) u * cut (s j) u) =
    mixed (root (s i)) (root (s j))

/-- Bundle the required moments and the signed cost in a finite vector. -/
def family (s : I → ℝ) (φ : ℝ → ℝ) (u : ℝ) : I ⊕ I × I ⊕ Unit → ℝ
  | .inl i => volumeWeight u * cut (s i) u
  | .inr (.inl (i,j)) => volumeWeight u * (cut (s i) u * cut (s j) u)
  | .inr (.inr _) => volumeWeight u * φ u

/-- The weighted family of moments and signed cost is continuous. -/
lemma family_cont (s : I → ℝ) (φ : ℝ → ℝ) (h : ∀ i, 0 ≤ s i)
    (c : Continuous (fun u => volumeWeight u * φ u)) : Continuous (family s φ) := by
  apply continuous_pi
  rintro (i|⟨i,j⟩|_)
  · exact continuous_w (root_pos (h i))
  · exact continuous_pair (root_pos (h i)) (root_pos (h j))
  · exact c

/-! Finite quadrature for costscaleprice.tex with the signed cost (sec:scaleprice). -/

/-- Choose a single finite quadrature rule exact on all moments and the signed cost. -/
theorem exact_grid [Fintype I] (s : I → ℝ) (φ : ℝ → ℝ) (h : ∀ i, 0 ≤ s i)
    (c : Continuous (fun u => volumeWeight u * φ u)) :
    ∃ Q : Grid, Fits Q s ∧ Q.avg φ = ∫ u in (0:ℝ)..1, volumeWeight u * φ u := by
  classical
  obtain ⟨n,w,z,p,l,m⟩ := finite_integral _ (family_cont s φ h c).continuousOn
  let Q : Grid := ⟨n,z,fun j => w j * volumeWeight (z j),l,fun j =>
    mul_nonneg (p j) (weight_nn (l j))⟩
  refine ⟨Q,⟨h,?_,?_⟩,?_⟩
  · intro i
    have e := first (root_pos (h i))
    rw [tenth (h i)] at e
    refine Eq.trans ?_ ((m (.inl i)).trans e)
    exact Finset.sum_congr rfl fun _ _ => mul_assoc ..
  · intro i j
    refine Eq.trans ?_ (m (.inr (.inl (i,j))))
    exact Finset.sum_congr rfl fun _ _ => mul_assoc ..
  refine Eq.trans ?_ (m (.inr (.inr ())))
  exact Finset.sum_congr rfl fun _ _ => mul_assoc ..

variable {Q : Grid} {s : I → ℝ}

/-- Recover the square moment from the mixed moments. -/
lemma Fits.square (m : Fits Q s) (i : I) :
    Q.avg (fun u => cut (s i) u ^ 2) = 74/69 * (s i)^2 := by
  simp_rw [sq,m.joint,same (root_pos (m.pos i)),tenth (m.pos i),sq]

/-- Restrict an exact rule to any reindexed subfamily. -/
lemma Fits.sub {J : Type} (m : Fits Q s) (f : J → I) : Fits Q (fun j => s (f j)) :=
  ⟨fun j => m.pos (f j),fun j => m.mass (f j),fun i j => m.joint (f i) (f j)⟩

end MIPStar.GapFormal.ScalePrice.Grove.Ramp

/-! costscaleprice.tex. The spectral soft cutoff and the hard cutoff
together form a path, in arbitrary finite dimension (sec:scaleprice). -/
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

section
variable {X : Op ι} (a : 0 ≤ X)

/-- The power cutoff J for X. -/
def J (u : ℝ) := act a fun i => cut (eig a i) u

/-- Hard spectral cutoff paired with J. -/
def hard (u : ℝ) := act a fun i => flag (root (eig a i)) u

/-- Continuous linear form of spectral diagonal evaluation. -/
def actC : (ι → ℝ) →L[ℝ] Op ι := (act a).toLinearMap.toContinuousLinearMap

/-- The soft spectral cutoff is positive. -/
lemma cut_nn (u : ℝ) : 0 ≤ J a u := by
  rw [← map_zero (act a)]
  exact act_mono a fun _ => wave_nn ..

/-- The soft cutoff is at most the identity. -/
lemma cut_le (p : 0 ≤ u) : J a u ≤ 1 := by
  rw [← map_one (act a)]
  exact act_mono a fun i => wave_le (root_pos (eig_nonneg a i)) p

/-- The hard cutoff is positive. -/
lemma hard_nn (u : ℝ) : 0 ≤ hard a u := by
  rw [← map_zero (act a)]
  apply act_mono a
  intro i
  simp only [Pi.zero_apply,flag]
  split <;> norm_num

/-- Differentiate the soft cutoff using its hard cutoff correction. -/
lemma cut_d (p : 0 < u) (q : u < 1) :
    HasDerivWithinAt (J a) (speed u • (J a u-hard a u)) (Ioi u) u := by
  unfold J hard
  rw [← map_sub,← map_smul]
  apply (actC a).hasFDerivAt.comp_hasDerivWithinAt u
    (f := fun v i => cut (eig a i) v)
  apply hasDerivWithinAt_pi.mpr
  exact fun i => dw (root_pos (eig_nonneg a i)) p q

/-- The soft operator path is continuous. -/
lemma cut_cont : Continuous (J a) := by
  apply (actC a).continuous.comp (f := fun v i => cut (eig a i) v)
  exact continuous_pi fun i => continuous_wave (root_pos (eig_nonneg a i))

/-- Continuity of all weighted coordinates gives continuity of the weighted operator. -/
lemma cut_w (f : ℝ → ℝ)
    (h : ∀ {y : ℝ}, 0 ≤ y → Continuous (fun u => f u * wave y u)) :
    Continuous (fun u => f u • J a u) := by
  unfold J
  simp_rw [← map_smul]
  apply (actC a).continuous.comp (f := fun v => f v • (fun i => cut (eig a i) v))
  exact continuous_pi fun i => h (root_pos (eig_nonneg a i))

/-- The soft and hard spectral cutoffs satisfy the path conditions. -/
theorem path_J : Path (J a) (hard a) :=
  ⟨cut_cont a,cut_w a _ continuous_w,cut_w a _ continuous_r,cut_nn a,
    fun _ => cut_le a,hard_nn a,fun _ z => cut_d a z.1 z.2⟩

end

/-! Averaging cutoffs in costscaleprice.tex, first at a point then
across all points (sec:scaleprice). -/
section

/-- Average a finite family of matrix paths at each parameter. -/
def bary (p : Draw A) (f : A → ℝ → Op ι) (u : ℝ) := mix p.w fun i => f i u

omit [DecidableEq ι] [Fintype ι] in
/-- Finite averaging preserves continuity of the paths. -/
lemma bary_cont (p : Draw A) (f : A → ℝ → Op ι) (c : ∀ i, Continuous (f i)) :
    Continuous (bary p f) :=
  continuous_finset_sum _ fun i _ => continuous_const.smul (c i)

omit [DecidableEq ι] [Fintype ι] in
/-- A common continuous weighting of each path passes through averaging. -/
lemma bary_weight (p : Draw A) (f : A → ℝ → Op ι) (r : ℝ → ℝ)
    (c : ∀ i, Continuous (fun u => r u • f i u)) :
    Continuous (fun u => r u • bary p f u) := by
  simp_rw [bary,← m_scale]
  exact bary_cont p (fun i u => r u • f i u) c

omit [DecidableEq ι] in
/-- Average the right derivative identities with their correction terms. -/
lemma bary_d (p : Draw A) {f g : A → ℝ → Op ι} (d : ∀ i,
    HasDerivWithinAt (f i) (speed u • (f i u-g i u)) (Ioi u) u) :
    HasDerivWithinAt (bary p f)
      (speed u • (bary p f u - bary p g u)) (Ioi u) u := by
  unfold bary
  rw [← m_sub,← m_scale]
  exact HasDerivWithinAt.fun_sum (A := fun i v => p.w i • f i v) fun i _ =>
    (d i).const_smul (p.w i)

/-- Averages of admissible path pairs remain admissible. -/
theorem bary_path (p : Draw A) {f g : A → ℝ → Op ι} (h : ∀ i, Path (f i) (g i)) :
    Path (bary p f) (bary p g) where
  cont := bary_cont p f fun i => (h i).cont
  weighted := bary_weight p f _ fun i => (h i).weighted
  radial := bary_weight p f _ fun i => (h i).radial
  pos u := mix_nn p.pos _ fun i => (h i).pos u
  le u l := mix_le p.pos p.total _ fun i => (h i).le u l
  hard u := mix_nn p.pos _ fun i => (h i).hard u
  deriv u k := bary_d p fun i => (h i).deriv u k

end

/-! costreuse.tex eq:returnflow with costrest.tex retained penalty.
The right side of the static comparison is a quadratic form. -/
variable [Nonempty F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
open Fee

/-- Price operator P of the return argument. K is the source charge. -/
def priceOp (K : Op ι) := (1/(β-1)) • geo S K

/-- A positive charge gives a positive price operator. -/
lemma price_pos {K : Op ι} (h : 0 ≤ K) : 0 ≤ priceOp S K :=
  smul_nonneg (by norm_num [β]) (geo_pos S h)

/-- Write the normalized price as a multiple of the resolvent. -/
lemma price_eq (K : Op ι) : priceOp S K = (1/f₀) • resol S K := by
  rw [priceOp,geo,LinearMap.smul_apply,smul_smul]
  norm_num [f₀,β,lam,α,ν,Fee.d]

/-- Static quadratic cost of a cutoff against a price operator. -/
def digest (P X : Op ι) := β^2/(2*θ) * tr (P*X^2) + ce*β^2*energy S X

/-- Pointwise retained-penalty bound at all matrix contractions. -/
def Static (K : Op ι) : Prop :=
  ∀ (X : Op ι) (h : 0 ≤ X), X ≤ 1 → reward h ≤ digest S (priceOp S K) X

/-- The averaged pinching channel preserves continuity of paths. -/
lemma continuous_D (h : Continuous G) : Continuous (fun u => D S (G u)) := by
  unfold D mix HS.pinch
  exact continuous_finset_sum _ fun _ _ => continuous_const.smul
    (continuous_finset_sum _ fun _ _ => continuous_const.smul
      (continuous_finset_sum _ fun _ _ => (continuous_const.mul h).mul continuous_const))

variable {Z : ℝ → Op ι} (k : Path G Z)
include k

/-- The volume weighted square extends continuously. -/
lemma path_square : Continuous (fun u => volumeWeight u • (G u)^2) := by
  simp_rw [pow_two,← Matrix.smul_mul]
  exact k.weighted.mul k.cont

/-- The volume weighted quadratic score extends continuously. -/
lemma path_score : Continuous (fun u => volumeWeight u * score (G u)) := by
  simp_rw [score,mul_add,mul_left_comm (volumeWeight _) _ (tr _),← tr_smul (volumeWeight _)]
  exact (continuous_const.mul (continuous_tr k.weighted)).add
    (continuous_const.mul (continuous_tr (path_square k)))

/-- The volume weighted energy extends continuously. -/
lemma path_energy : Continuous (fun u => volumeWeight u * energy S (G u)) := by
  simp_rw [energy,mul_sub,← tr_smul,← Matrix.smul_mul]
  exact (continuous_tr (k.weighted.mul k.cont)).sub
    (continuous_tr (k.weighted.mul (continuous_D S k.cont)))

/-- The full weighted static cost extends continuously. -/
lemma path_digest (P : Op ι) :
    Continuous (fun u => volumeWeight u * digest S P (G u)) := by
  simp_rw [digest,mul_add,mul_left_comm (volumeWeight _) _ (tr _),
    mul_left_comm (volumeWeight _) _ (energy _ _),← tr_smul (volumeWeight _),← Matrix.mul_smul]
  exact (continuous_const.mul (continuous_tr (continuous_const.mul (path_square k)))).add
    (continuous_const.mul (path_energy S k))

end Ramp
end Grove
end MIPStar.GapFormal.ScalePrice
