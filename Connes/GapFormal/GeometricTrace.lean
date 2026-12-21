import Connes.GapFormal.ViewInsertion

/-! Dinur/paper/costcharge.tex eq:capoperators and costweighted.tex.
Order comparison for a discounted positive map, without infinite
matrix sums. The dimension is arbitrary and can be zero. -/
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
variable [DecidableEq ι] {α : ℝ}
open Filter Topology
open BridgeLift

/-- Bound a positive matrix above by the sum of its eigenvalues times the identity. -/
lemma positive_ceiling {X : Op ι} (h : 0 ≤ X) :
    ∃ c : ℝ, 0 ≤ c ∧ X ≤ c • (1 : Op ι) := by
  let c := ∑ i, eig h i
  have e : eig h ≤ c • (1 : ι → ℝ) := by
    intro i
    rw [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
    exact single_le_sum (f:=eig h) (fun j _ => eig_nonneg h j) (mem_univ i)
  have g := act_mono h e
  rw [act_eig,map_smul,map_one] at g
  exact ⟨c,sum_nonneg fun i _ => eig_nonneg h i,g⟩

/-- Every Hermitian matrix has a nonnegative scalar upper bound. -/
lemma ceiling_exists {X : Op ι} (h : Xᴴ = X) : ∃ c : ℝ, 0 ≤ c ∧ X ≤ c • (1 : Op ι) := by
  have h₁ := Channel.sq_pos h
  have h₂ := Channel.sq_pos (R:=1-X) (by rw [conjTranspose_sub,conjTranspose_one,h])
  obtain ⟨r,hr,hu⟩ := positive_ceiling (add_nonneg (zero_le_one : (0:Op ι) ≤ 1) h₁)
  refine ⟨r,hr,le_trans ?_ hu⟩
  have e : 0 ≤ ((1:Op ι)+X^2-X)+((1:Op ι)+X^2-X) := by
    convert add_nonneg (add_nonneg (zero_le_one : (0:Op ι) ≤ 1) h₁) h₂ using 1
    noncomm_ring
  rw [← two_smul ℝ] at e
  have k := smul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) e
  rw [smul_smul,show (1/2:ℝ)*2 = 1 by norm_num,one_smul] at k
  exact sub_nonneg.mp k

/-- Geometrically vanishing upper bounds force a Hermitian matrix below zero. -/
lemma squeeze_zero {c : ℝ} {X : Op ι} (h : Xᴴ = X) (ha : 0 ≤ α) (hb : α < 1)
    (g : ∀ n : ℕ, X ≤ (α^n*c) • (1 : Op ι)) : X ≤ 0 := by
  apply form_le h conjTranspose_zero
  intro u
  have ht : Tendsto (fun n : ℕ => α^n*c*N₂ u) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one ha hb).mul_const c).mul_const (N₂ u)
  rw [zero_mulVec,iz]
  refine ge_of_tendsto' ht fun n => ?_
  simpa only [smul_mulVec,one_mulVec,ip_smul_r,ip_self] using to_forms (g n) u

/-- The map only needs to preserve upper scalar bounds on the specified input. Also applies to a
conjugation by a contraction. -/
theorem remove_tail {X Y : Op ι} (h : Xᴴ = X) (ha : 0 ≤ α) (hb : α < 1)
    (g : X ≤ α • Y)
    (m : ∀ r : ℝ, 0 ≤ r → X ≤ r • (1 : Op ι) → Y ≤ r • (1 : Op ι)) : X ≤ 0 := by
  obtain ⟨c,hc,hu⟩ := ceiling_exists h
  apply squeeze_zero (c:=c) h ha hb
  intro n
  induction n with
  | zero => simpa using hu
  | succ n ih =>
    have he := m (α^n*c) (mul_nonneg (pow_nonneg ha n) hc) ih
    rw [pow_succ',mul_assoc,← smul_smul]
    exact g.trans (smul_le_smul_of_nonneg_left he ha)

end

/-! Dinur/paper/costcharge.tex eq:capoperators. Linear structure
and covariance of the primary directional channel. -/
variable [DecidableEq ι] [Nonempty F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))

section
variable (X Y : Op ι)

/-- The mean channel preserves sums. -/
lemma L_add : L S (X+Y) = L S X+L S Y := by
  simp only [L,Matrix.mul_add,Matrix.add_mul,sum_add_distrib,m_add]

/-- The mean channel preserves differences. -/
lemma L_sub : L S (X-Y) = L S X-L S Y := by
  simp only [L,Matrix.mul_sub,Matrix.sub_mul,sum_sub_distrib,m_sub]

/-- Real scaling commutes with the mean channel. -/
lemma L_scale (t : ℝ) : L S (t • X) = t • L S X := by
  simp only [L,Matrix.mul_smul,Matrix.smul_mul,← Finset.smul_sum,m_scale]

/-- Complex scaling commutes with the mean channel. -/
lemma L_cscale (t : ℂ) : L S (t • X) = t • L S X := by
  simp only [L,Matrix.mul_smul,Matrix.smul_mul,← Finset.smul_sum,mix]
  rw [Finset.smul_sum]
  exact sum_congr rfl fun x _ => smul_comm _ t _

/-- The mean channel respects adjoints. -/
lemma L_star : L S Xᴴ = (L S X)ᴴ := by
  simp only [L,mix,conjTranspose_sum,conjTranspose_smul,star_trivial,conjTranspose_mul,
    mean_star,Matrix.mul_assoc]

/-- The mean channel sends the identity below itself. -/
lemma L_upper : L S 1 ≤ 1 :=
  (compare_channels S 1 zero_le_one).trans_eq (D_one S)

/-- The mean channel preserves a nonnegative scalar upper bound. -/
lemma L_bound {A : Op ι} (r : ℝ) (hr : 0 ≤ r) (h : A ≤ r • (1 : Op ι)) :
    L S A ≤ r • (1 : Op ι) := by
  refine (L_mono S h).trans ?_
  rw [L_scale]
  exact smul_le_smul_of_nonneg_left (L_upper S) hr

/-- Move a remote right factor outside the channel. -/
lemma L_mul (h : side S Y) : L S (X*Y) = L S X*Y := by
  have e (z a) : (S.M z).E a * (X*Y) * (S.M z).E a =
      (S.M z).E a * X * (S.M z).E a * Y := by
    simp only [Matrix.mul_assoc,(mean_comm S h z a).eq]
  simp only [L,e,← Matrix.sum_mul,m_right]

/-- Move a remote left factor outside the channel. -/
lemma mul_L (h : side S Y) : L S (Y*X) = Y*L S X := by
  have e (z a) : (S.M z).E a * (Y*X) * (S.M z).E a =
      Y * ((S.M z).E a * X * (S.M z).E a) := by
    simp only [← Matrix.mul_assoc,(mean_comm S h z a).eq]
  simp only [L,e,← Matrix.mul_sum,m_left]

end

/-! The geometric
inverse on all complex matrices via a finite-dimensional linear map.
Order comparisons only use Hermitian inputs. -/
open Fee

section

/-- The discount is positive. -/
lemma alpha_pos : 0 < α := by norm_num [Fee.α,Fee.ν,Fee.d,Fee.lam,Fee.β]
/-- The discount is strictly below one. -/
lemma alpha_lt : α < 1 := by norm_num [Fee.α,Fee.ν,Fee.d,Fee.lam,Fee.β]

/-- Subtract the discounted mean channel from the identity map. -/
def step : Op ι →ₗ[ℝ] Op ι where
  toFun X := X - α • L S X
  map_add' X Y := by rw [L_add,smul_add]; abel
  map_smul' r X := by
    change _ = r • (X-α • L S X)
    rw [L_scale,smul_sub,smul_comm α]

variable {X Y : Op ι}

/-- Evaluate the discounted difference on a matrix. -/
lemma step_eq (X : Op ι) : step S X = X - α • L S X := rfl

/-- The discounted difference respects adjoints. -/
lemma step_star (X : Op ι) : step S Xᴴ = (step S X)ᴴ := by
  rw [step_eq,step_eq,L_star,conjTranspose_sub,conjTranspose_smul,star_trivial]

/-- A nonpositive discounted difference forces a Hermitian input below zero. -/
lemma step_neg (h : Xᴴ = X) (e : step S X ≤ 0) : X ≤ 0 :=
  remove_tail h alpha_pos.le alpha_lt (sub_nonpos.mp e) (L_bound S)

/-- The discounted difference reflects order on Hermitian inputs. -/
lemma step_order (h : Xᴴ = X) (k : Yᴴ = Y) (e : step S X ≤ step S Y) : X ≤ Y := by
  apply sub_nonpos.mp
  apply step_neg S (by rw [conjTranspose_sub,h,k])
  rw [map_sub]
  exact sub_nonpos.mpr e

/-- Its Hermitian kernel is trivial. -/
lemma trivial_step (h : Xᴴ = X) (e : step S X = 0) : X = 0 :=
  le_antisymm (step_neg S h e.le)
    (step_order S conjTranspose_zero h (by rw [map_zero,e]))

/-- The discounted difference is injective on all complex matrices. -/
theorem step_inj : Function.Injective (step S) := by
  intro R T g
  apply sub_eq_zero.mp
  let X := R-T
  have e : step S X = 0 := by rw [show X = R-T from rfl,map_sub,g,sub_self]
  have k : step S Xᴴ = 0 := by rw [step_star,e,conjTranspose_zero]
  have h := trivial_step S (X:=X+Xᴴ)
    (by rw [conjTranspose_add,conjTranspose_conjTranspose,add_comm])
    (by rw [map_add,e,k,add_zero])
  have f : step S (Complex.I • (X-Xᴴ)) = 0 := by
    have he : X-Xᴴ = α • L S (X-Xᴴ) :=
      sub_eq_zero.mp (by rw [← step_eq,map_sub,e,k,sub_self])
    rw [step_eq,L_cscale,smul_comm α]
    exact sub_eq_zero.mpr (congrArg (Complex.I • ·) he)
  have h' := trivial_step S (X:=Complex.I • (X-Xᴴ)) (by
    rw [conjTranspose_smul,Complex.star_def,Complex.conj_I,conjTranspose_sub,
      conjTranspose_conjTranspose,neg_smul,← smul_neg,neg_sub]) f
  have e' := sub_eq_zero.mp ((smul_eq_zero.mp h').resolve_left Complex.I_ne_zero)
  rw [← e',← two_smul ℝ] at h
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

/-- Finite dimensionality gives surjectivity. -/
theorem step_onto : Function.Surjective (step S) :=
  LinearMap.surjective_of_injective (step_inj S)

end

/-! Construct the positive
inverse of I−αL. The geometric probability law includes a factor 1−α. -/
section

/-- Invert the discounted difference by finite dimensional linear algebra. -/
def resol := (LinearEquiv.ofBijective (step S) ⟨step_inj S,step_onto S⟩).symm.toLinearMap
/-- Normalize the inverse to give the geometric average. -/
def geo : Op ι →ₗ[ℝ] Op ι := (1-α) • resol S

variable (X Y : Op ι)
/-- The inverse solves the discounted equation. -/
lemma step_resol : step S (resol S X) = X :=
  (LinearEquiv.ofBijective (step S) ⟨step_inj S,step_onto S⟩).apply_symm_apply X

/-- The inverse recovers an input from its discounted difference. -/
lemma resol_step : resol S (step S X) = X := by
  apply step_inj S
  rw [step_resol]

/-- Apply the discounted difference to the normalized inverse. -/
lemma step_geo : step S (geo S X) = (1-α) • X := by
  rw [geo,LinearMap.smul_apply,map_smul,step_resol]

/-- Separate the initial term of the geometric average. -/
lemma geo_eq : geo S X = (1-α) • X + α • L S (geo S X) :=
  sub_eq_iff_eq_add.mp (step_geo S X)

/-- The geometric average preserves locality. -/
lemma geo_local (h : Local S X) : Local S (geo S X) := by
  intro Z hz
  unfold Commute SemiconjBy
  apply step_inj S
  rw [step_eq,step_eq,L_mul _ _ _ hz,mul_L _ _ _ hz,← Matrix.smul_mul,← Matrix.mul_smul,
    ← Matrix.sub_mul,← Matrix.mul_sub,← step_eq,step_geo,Matrix.smul_mul,Matrix.mul_smul,
    (h Z hz).eq]

variable {X Y}
/-- The inverse preserves Hermitian matrices. -/
lemma resol_star (h : Xᴴ = X) : (resol S X)ᴴ = resol S X := by
  apply step_inj S; rw [step_star,step_resol,h]

/-- The inverse preserves positivity. -/
lemma resol_pos (h : 0 ≤ X) : 0 ≤ resol S X := by
  apply step_order S conjTranspose_zero (resol_star S h.posSemidef.isHermitian.eq)
  rw [map_zero,step_resol]; exact h

/-- The inverse preserves order. -/
lemma resol_mono (h : X ≤ Y) : resol S X ≤ resol S Y := by
  rw [← sub_nonneg,← map_sub]
  exact resol_pos S (sub_nonneg.mpr h)

/-- The geometric average preserves positivity. -/
lemma geo_pos (h : 0 ≤ X) : 0 ≤ geo S X :=
  smul_nonneg (sub_nonneg.mpr alpha_lt.le) (resol_pos S h)

/-- The geometric average preserves order. -/
lemma geo_mono (h : X ≤ Y) : geo S X ≤ geo S Y := by
  rw [← sub_nonneg,← map_sub]
  exact geo_pos S (sub_nonneg.mpr h)

/-- The geometric average sends the identity below itself. -/
lemma geo_one : geo S 1 ≤ 1 := by
  refine step_order S (geo_pos S zero_le_one).posSemidef.isHermitian.eq conjTranspose_one ?_
  rw [step_geo,step_eq,sub_smul,one_smul]
  exact sub_le_sub le_rfl (smul_le_smul_of_nonneg_left (L_upper S) alpha_pos.le)

/-- The geometric average preserves an identity upper bound. -/
lemma geo_bound (h : X ≤ 1) : geo S X ≤ 1 := (geo_mono S h).trans (geo_one S)

end

/-! Dinur/paper/costcharge.tex eq:charge. Move the whole geometric
inverse across a trace, including in the noncommuting case. -/
open HS

variable (X Y : Op ι)

omit [DecidableEq ι] in
/-- Real trace commutes with a finite matrix average. -/
lemma mixed_trace (p : Draw A) (T : A → Op ι) :
    tr (mix p.w T) = p.E (fun a => tr (T a)) := by
  simp only [mix,tr_sum,tr_smul,Draw.E]

omit [DecidableEq ι] in
/-- Move a sandwich across a trace pairing. -/
lemma turn (Z : Op ι) : tr (Z*X*Z*Y) = tr (X*(Z*Y*Z)) := by
  rw [← Matrix.mul_assoc X,← Matrix.mul_assoc X,rotate _ Z]
  simp only [Matrix.mul_assoc]

/-- The mean channel is symmetric for the trace pairing. -/
theorem L_trace : tr (L S X * Y) = tr (X * L S Y) := by
  simp only [L,← m_right,← m_left,mixed_trace,Matrix.sum_mul,Matrix.mul_sum,tr_sum,turn X Y]

/-- The pinching channel is symmetric for the trace pairing. -/
theorem D_trace : tr (D S X * Y) = tr (X * D S Y) := by
  simp only [D,← m_right,← m_left,mixed_trace,HS.pinch,Matrix.sum_mul,Matrix.mul_sum,
    tr_sum,turn X Y]

/-- The discounted difference is symmetric for the trace pairing. -/
theorem step_trace : tr (step S X * Y) = tr (X * step S Y) := by
  simp only [step_eq,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_smul,Matrix.smul_mul,
    tr_sub,tr_smul,L_trace]

/-- The inverse is symmetric for the trace pairing. -/
theorem resol_trace : tr (resol S X * Y) = tr (X * resol S Y) := by
  have e := step_trace S (resol S X) (resol S Y)
  rw [step_resol,step_resol] at e
  exact e.symm

/-- The geometric average is symmetric for the trace pairing. -/
theorem geo_trace : tr (geo S X * Y) = tr (X * geo S Y) := by
  rw [geo,LinearMap.smul_apply,LinearMap.smul_apply,Matrix.smul_mul,Matrix.mul_smul,
    tr_smul,tr_smul,resol_trace]

end Channel
end MIPStar.GapFormal.ScalePrice
