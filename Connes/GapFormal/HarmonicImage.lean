import Connes.GapFormal.HarmonicGrid

/-! The common positive action in costblock.tex eq:embedded. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 600000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Harmonic
open Fee Bill Flow BridgeLift Ramp
open scoped Matrix.Norms.L2Operator

open Block
variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y) (Q : Scheme)


/-- Evaluate the feature function on a spectrum (eq:embedded). -/
def filterOp (u : ℝ) := act a (fun i => feature Q.scale (eig a i) u)
/-- Multiply the spectral feature by the input (eq:embedded). -/
def image (u : ℝ) := X * filterOp a Q u

/-- Average the sandwiches of the input effect by the feature operators (eq:embedded). -/
def reduce (M : Op ι) :=
  ∑ j, Q.w j • (filterOp a Q (Q.node j) * M * filterOp a Q (Q.node j))

/-- Each feature operator is Hermitian (eq:embedded). -/
lemma filter_star (u : ℝ) : (filterOp a Q u)ᴴ = filterOp a Q u := act_hermitian _ _

/-- The feature operator commutes with the input (eq:embedded). -/
lemma filter_comm (u : ℝ) : filterOp a Q u * X = X * filterOp a Q u :=
  (fc_comm_x a (fun x => feature Q.scale x u)).eq

/-- Scalar feature multiplied by its spectral coordinate (eq:embedded). -/
def level (x u : ℝ) := x * feature Q.scale x u

/-- Identify the weighted feature as a spectral multiplier (eq:embedded). -/
lemma image_eq (u : ℝ) : image a Q u = act a (fun i => level Q (eig a i) u) := by
  have m : eig a * (fun i => feature Q.scale (eig a i) u) = (fun i => level Q (eig a i) u) :=
    rfl
  rw [← m,map_mul,act_eig]
  rfl

/-- The weighted feature operator is positive (eq:embedded). -/
lemma image_nn (u : ℝ) : 0 ≤ image a Q u := by
  rw [image_eq,← map_zero (act a)]
  exact act_mono a fun i => mul_nonneg (eig_nonneg a i) (feature_nn (eig_nonneg a i) _)

/-- The weighted feature operator is Hermitian (eq:embedded). -/
lemma image_star (u : ℝ) : (image a Q u)ᴴ = image a Q u :=
    (image_nn a Q u).posSemidef.isHermitian.eq

/-- The averaged sandwich preserves positivity (eq:embedded). -/
lemma reduce_pos {M : Op ι} (p : 0 ≤ M) : 0 ≤ reduce a Q M :=
  sum_nonneg fun i _ => smul_nonneg (Q.pos i) (self_nn p (filter_star a Q _))

/-- The averaged sandwich preserves finite sums (eq:embedded). -/
lemma reduce_sum (M : A → Op ι) :
    ∑ i, reduce a Q (M i) = reduce a Q (∑ i, M i) := by
  simp only [reduce,Matrix.mul_sum,Matrix.sum_mul,Finset.smul_sum]
  rw [sum_comm]

#print axioms image_nn
#print axioms reduce_pos
#print axioms reduce_sum
end Harmonic
end Grove
end MIPStar.GapFormal.ScalePrice
