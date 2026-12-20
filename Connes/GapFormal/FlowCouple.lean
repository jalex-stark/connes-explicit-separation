import Connes.GapFormal.FlowDeficit

/-! Cost of changing eigenbases in costreuse.tex. The joint weights
are the squared overlaps of the two orthonormal bases. -/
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


/-- Sum a bivariate spectral function against squared eigenbasis overlaps (sec:reuse). -/
def couple (f : ℝ → ℝ → ℝ) :=
  ∑ i, ∑ j, f (eig a i) (eig b j) * sqF (tile a b 1 i j)

variable (f g : ℝ → ℝ → ℝ)

/-- The overlap sum preserves addition (sec:reuse). -/
lemma couple_add : couple a b (fun x y => f x y + g x y) = couple a b f + couple a b g := by
  simp only [couple,add_mul,sum_add_distrib]

/-- The overlap sum preserves differences (sec:reuse). -/
lemma couple_sub : couple a b (fun x y => f x y - g x y) = couple a b f - couple a b g := by
  simp only [couple,sub_mul,sum_sub_distrib]

/-- Take a common scalar outside the overlap sum (sec:reuse). -/
lemma couple_scale (r : ℝ) :
    couple a b (fun x y => r*f x y) = r*couple a b f := by
  simp only [couple,mul_assoc,Finset.mul_sum]

/-- Compare overlap sums pointwise on the two spectra (sec:reuse). -/
lemma couple_mono {f g : ℝ → ℝ → ℝ}
    (h : ∀ i j, f (eig a i) (eig b j) ≤ g (eig a i) (eig b j)) :
    couple a b f ≤ couple a b g :=
  sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (h i j) (sqF_nn _)

/-- Products of scalar functions yield a trace pairing (sec:reuse). -/
lemma couple_prod (u v : ℝ → ℝ) :
    couple a b (fun x y => u x*v y) = tr (fc a u * fc b v) := by
  have e := Block.weighted a b 1 (u ∘ eig a) (v ∘ eig b)
  rw [conjTranspose_one,Matrix.one_mul,Matrix.mul_one] at e
  exact e

/-- The left marginal is the spectral trace of the first matrix (sec:reuse). -/
lemma couple_l (u : ℝ → ℝ) : couple a b (fun x _ => u x) = spectral u X := by
  simpa only [Pi.one_apply,mul_one,map_one,Matrix.mul_one,spectral_eq a]
    using couple_prod a b u 1

/-- The right marginal is the spectral trace of the second matrix (sec:reuse). -/
lemma couple_r (u : ℝ → ℝ) : couple a b (fun _ y => u y) = spectral u Y := by
  simpa only [Pi.one_apply,one_mul,map_one,Matrix.one_mul,spectral_eq b]
    using couple_prod a b 1 u

/-- Pair a first order change with a function of the starting matrix (sec:reuse). -/
lemma couple_step (u : ℝ → ℝ) :
    couple a b (fun x y => u x*(y-x)) = tr (fc a u*(Y-X)) := by
  simp_rw [mul_sub]
  rw [couple_sub]
  change couple a b (fun x y => u x*id y)-couple a b (fun x _ => (u*(id : ℝ → ℝ) : ℝ → ℝ) x) = _
  rw [couple_prod a b u id,couple_l a b (u*id),spectral_eq a,
    map_mul,fc_id,fc_id,tr_sub]

/-- Squared eigenvalue displacement integrates to squared Frobenius distance (sec:reuse). -/
lemma couple_dist : couple a b (fun x y => (y-x)^2) = sqF (Y-X) := by
  unfold couple
  have e := Block.resolve a b (X*1-1*Y)
  simp only [tile_comm,Block.sq_scale] at e
  rw [Matrix.mul_one,Matrix.one_mul] at e
  rw [← neg_sub X Y,show sqF (-(X-Y)) = sqF (X-Y) by
    rw [sqF,dot,conjTranspose_neg,neg_mul_neg]; rfl,← e]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by dsimp only; ring

#print axioms couple_step
#print axioms couple_dist
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice
