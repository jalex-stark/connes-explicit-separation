import Connes.GapFormal.FlowDeficit

/-! Cost of changing eigenbases in costreuse.tex. The joint weights
are the squared overlaps of the two orthonormal bases (sec:reuse). -/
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

namespace Flow
open Fee Bill
open scoped Matrix.Norms.L2Operator
open BridgeLift Block

variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y)

section

/-- Sum a bivariate spectral function against squared eigenbasis overlaps. -/
def couple (f : ℝ → ℝ → ℝ) :=
  ∑ i, ∑ j, f (eig a i) (eig b j) * sqF (tile a b 1 i j)

variable (f g : ℝ → ℝ → ℝ)

/-- The overlap sum preserves addition. -/
lemma couple_add : couple a b (fun x y => f x y + g x y) = couple a b f + couple a b g := by
  simp only [couple,add_mul,sum_add_distrib]

/-- The overlap sum preserves differences. -/
lemma couple_sub : couple a b (fun x y => f x y - g x y) = couple a b f - couple a b g := by
  simp only [couple,sub_mul,sum_sub_distrib]

/-- Take a common scalar outside the overlap sum. -/
lemma couple_scale (r : ℝ) :
    couple a b (fun x y => r*f x y) = r*couple a b f := by
  simp only [couple,mul_assoc,Finset.mul_sum]

/-- Compare overlap sums pointwise on the two spectra. -/
lemma couple_mono {f g : ℝ → ℝ → ℝ}
    (h : ∀ i j, f (eig a i) (eig b j) ≤ g (eig a i) (eig b j)) :
    couple a b f ≤ couple a b g :=
  sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (h i j) (sqF_nn _)

/-- Products of scalar functions yield a trace pairing. -/
lemma couple_prod (u v : ℝ → ℝ) :
    couple a b (fun x y => u x*v y) = tr (fc a u * fc b v) := by
  have e := Block.weighted a b 1 (u ∘ eig a) (v ∘ eig b)
  rw [conjTranspose_one,Matrix.one_mul,Matrix.mul_one] at e
  exact e

/-- The left marginal is the spectral trace of the first matrix. -/
lemma couple_l (u : ℝ → ℝ) : couple a b (fun x _ => u x) = spectral u X := by
  simpa only [Pi.one_apply,mul_one,map_one,Matrix.mul_one,spectral_eq a]
    using couple_prod a b u 1

/-- The right marginal is the spectral trace of the second matrix. -/
lemma couple_r (u : ℝ → ℝ) : couple a b (fun _ y => u y) = spectral u Y := by
  simpa only [Pi.one_apply,one_mul,map_one,Matrix.one_mul,spectral_eq b]
    using couple_prod a b 1 u

/-- Pair a first order change with a function of the starting matrix. -/
lemma couple_step (u : ℝ → ℝ) :
    couple a b (fun x y => u x*(y-x)) = tr (fc a u*(Y-X)) := by
  simp_rw [mul_sub]
  rw [couple_sub]
  change couple a b (fun x y => u x*id y)-couple a b (fun x _ => (u*(id : ℝ → ℝ) : ℝ → ℝ) x) = _
  rw [couple_prod a b u id,couple_l a b (u*id),spectral_eq a,
    map_mul,fc_id,fc_id,tr_sub]

/-- Squared eigenvalue displacement integrates to squared Frobenius distance. -/
lemma couple_dist : couple a b (fun x y => (y-x)^2) = sqF (Y-X) := by
  unfold couple
  have e := Block.resolve a b (X*1-1*Y)
  simp only [tile_comm,Block.sq_scale] at e
  rw [Matrix.mul_one,Matrix.one_mul] at e
  rw [← neg_sub X Y,show sqF (-(X-Y)) = sqF (X-Y) by
    rw [sqF,dot,conjTranspose_neg,neg_mul_neg]; rfl,← e]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by dsimp only; ring

end

/-! costreuse.tex / costrest.tex. One-sided trace Taylor estimates,
without commutation or differentiable eigenvectors (sec:reuse). -/
section

include b
/-- Lift the lower quadratic bound on the clipped cubic to a trace inequality. -/
lemma clipped_trace {r : ℝ} (h : 0 ≤ r) (c : X ≤ r • (1:Op ι)) (d : Y ≤ r • (1:Op ι)) :
    spectral clipped X - tr (fc a demand*(Y-X)) - r*sqF (Y-X) ≤ spectral clipped Y := by
  have e := couple_mono a b
    (f := fun x y => clipped x - demand x*(y-x) - r*(y-x)^2)
    (g := fun _ y => clipped y)
    (fun i j => clipped_lower h (eig_ceiling a c i) (eig_ceiling b d j))
  rwa [couple_sub,couple_sub,couple_l,couple_step,couple_scale,couple_dist,couple_r] at e

/-- Bound the change of the deficit trace by its tangent and squared distance. -/
lemma deficit_trace :
    spectral deficit Y ≤ spectral deficit X -
      2*tr (fc a shortfall*(Y-X)) + sqF (Y-X) := by
  have e := couple_mono a b
    (f := fun _ y => deficit y)
    (g := fun x y => deficit x - 2*(shortfall x*(y-x)) + (y-x)^2)
    (fun i j => by dsimp only; rw [← mul_assoc]; exact deficit_upper _ _)
  rwa [couple_add,couple_sub,couple_l,couple_scale,couple_step,couple_dist,couple_r] at e

/-- Use the lower tangent bound for the deficit trace. -/
lemma deficit_tangent :
    spectral deficit X - 2*tr (fc a shortfall*(Y-X)) ≤ spectral deficit Y := by
  have e := couple_mono a b
    (f := fun x y => deficit x - 2*(shortfall x*(y-x)))
    (g := fun _ y => deficit y)
    (fun i j => by dsimp only; rw [← mul_assoc]; exact deficit_lower _ _)
  rwa [couple_sub,couple_l,couple_scale,couple_step,couple_r] at e

end

/-! costrest.tex. Pinching reduces the squared shortfall. A pointwise
version of completing the square pays the retained penalty (sec:inspect). -/
section
variable (P : Projectors A ι)

/-- Move pinching across a trace pairing. -/
lemma pinch_pair (X Y : Op ι) : tr (pinch P X * Y) = tr (X * pinch P Y) := by
  simp only [pinch,Matrix.mul_sum,Matrix.sum_mul,tr_sum,Channel.turn]

/-- Pinching preserves the real trace. -/
lemma pinch_total (X : Op ι) : tr (pinch P X) = tr X := by
  simpa only [pinch_one,Matrix.mul_one] using pinch_pair P X 1

/-- A function of the pinched matrix is fixed by pinching. -/
lemma pinch_fc (f : ℝ → ℝ) :
    pinch P (fc (pinch_pos P a) f) = fc (pinch_pos P a) f := by
  apply BridgeWalsh.proj_ext P
  intro i
  have e := fc_reduce (pinch_pos P a)
    ((pinch_left P X i).trans (pinch_right P X i).symm) f
  rw [pinch_right,e,Matrix.mul_assoc,(orth P i).sq]

include a in
/-- Pinching decreases the spectral deficit. -/
theorem deficit_pinch : spectral deficit (pinch P X) ≤ spectral deficit X := by
  have e := deficit_tangent (pinch_pos P a) a
  rwa [Matrix.mul_sub,tr_sub,← pinch_pair,pinch_fc a P shortfall,sub_self,mul_zero,sub_zero] at e

/-- The spectral shortfall is positive. -/
lemma shortfall_pos : 0 ≤ fc a shortfall := by
  rw [← map_zero (fc a)]
  exact fc_le a fun _ => shortfall_nn _

/-- The spectral shortfall dominates the untruncated difference. -/
lemma shortfall_le : keep • (1:Op ι)-X ≤ fc a shortfall := by
  have g : fc a (keep • (1:ℝ → ℝ)-id) ≤ fc a shortfall := by
    apply fc_le
    intro i
    rw [Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
    exact le_max_left _ _
  rwa [map_sub,map_smul,map_one,fc_id] at g

/-- Use the pinched shortfall to cover the weighted pinching defect. -/
theorem defect_pay (h : Yᴴ = Y) :
    keep*tr (defectOp P Y) - tr (X*defectOp P Y) ≤
      tr (fc (pinch_pos P a) shortfall * pinch P (Y*Y)) := by
  have r := bound_left (shortfall_le (pinch_pos P a)) (defect_pos P Y h)
  rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,tr_sub,tr_smul,pinch_pair,defect_pinched] at r
  exact r.trans (bound_right (by rw [← pow_two]; exact defect_le P Y h)
    (shortfall_pos _))

end

/-! costflow.tex. The trace-square sublevel set gives a compact
domain closed under all sufficiently small profitable insertions (sec:flow). -/

/-- Uniform trace bound for the optimization domain. -/
def radius (ι : Type) [Fintype ι] [DecidableEq ι] := 2*tr (1:Op ι)

/-- Positive operators whose squared norm is at most twice their trace. -/
def domain (ι : Type) [Fintype ι] [DecidableEq ι] :=
  {T : Op ι | 0 ≤ T ∧ sqF T ≤ 2*tr T}

/-- The trace bound is nonnegative. -/
lemma radius_nn : 0 ≤ radius ι := mul_nonneg (by norm_num) (positive zero_le_one)

/-- The trace of every feasible operator is bounded by the radius. -/
lemma domain_bound (p : X ∈ domain ι) : tr X ≤ radius ι := by
  have h := HS.cs (1:Op ι) X
  have g : sqF (1:Op ι) = tr (1:Op ι) := by rw [sqF,dot,conjTranspose_one,Matrix.one_mul]
  rw [g,dot,conjTranspose_one,Matrix.one_mul] at h
  have f := mul_le_mul_of_nonneg_left p.2 (positive (zero_le_one : (0:Op ι) ≤ 1))
  by_contra! c
  exact (not_lt_of_ge (h.trans f)) (by
    rw [pow_two,mul_left_comm,← mul_assoc,← radius]
    exact mul_lt_mul_of_pos_right c (radius_nn.trans_lt c))

/-- The operator domain is compact. -/
lemma domain_compact : IsCompact (domain ι) := by
  letI : CStarAlgebra (Op ι) := {}
  have h : Continuous (sqF (ι := ι) (κ := ι)) := by
    unfold sqF dot
    apply cont_trace.comp
    fun_prop
  exact (compact_mass (ι := ι) (radius ι)).of_isClosed_subset
    (IsClosed.inter (isClosed_le continuous_const continuous_id)
      (isClosed_le h (continuous_const.mul cont_trace)))
    (fun X p => ⟨p.1,domain_bound p⟩)

/-- Zero belongs to the operator domain. -/
lemma domain_zero : (0:Op ι) ∈ domain ι := ⟨le_rfl,by simp [sqF,dot,tr]⟩

/-- The domain contains every positive operator bounded by the affine slope. -/
lemma in_domain (a : 0 ≤ X) (h : X ≤ β • (1:Op ι)) : X ∈ domain ι := by
  have c := bound_left h a
  rw [Matrix.smul_mul,Matrix.one_mul,tr_smul] at c
  refine ⟨a,?_⟩
  rw [sqF,dot,a.posSemidef.isHermitian.eq]
  exact c.trans (mul_le_mul_of_nonneg_right (by norm_num [β]) (positive a))

end Flow
end Grove
end MIPStar.GapFormal.ScalePrice
