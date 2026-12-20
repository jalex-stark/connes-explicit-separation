import Connes.GapFormal.HarmonicSylvester

/-! costblock.tex eq:embedded. The exact saving from the positive
action equals the embedded correlation. -/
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


/-- Compute the reduction in effort using the Sylvester equation (eq:embedded). -/
lemma refund_eq (k : Exact Q (eig a)) {M : Op ι} (p : 0 ≤ M) :
    refund X M (reduce a Q M) = tr (X*M*X*reduce a Q M) := by
  let V := reduce a Q M
  have g : Vᴴ = V := (reduce_pos a Q p).posSemidef.isHermitian.eq
  have c := congrArg (fun Z : Op ι => tr (Z*V)) (sylvester a Q k M)
  change tr ((X*(X*V)+V*X*X)*V) = tr (((2:ℝ) • (X*M*X))*V) at c
  rw [Matrix.add_mul,Matrix.smul_mul,tr_add,tr_smul,cycle] at c
  change 2*tr (X*M*X*V) - sqF (X*V) = tr (X*M*X*V)
  rw [sqF,dot,conjTranspose_mul,g,a.posSemidef.isHermitian.eq]
  simp only [Matrix.mul_assoc] at c ⊢
  linarith only [c]

/-- Rearrange a filtered trace into a pairing of two weighted features (eq:embedded). -/
lemma filter_pair (M : Op ι) (u : ℝ) :
    tr (X*M*X*(filterOp a Q u*M*filterOp a Q u)) =
      tr (image a Q u*M*image a Q u*M) := by
  rw [← Matrix.mul_assoc,cycle,image]
  simp only [← Matrix.mul_assoc,filter_comm]

/-- Express the reduction as an average of embedded correlations (eq:embedded). -/
lemma embedded (k : Exact Q (eig a)) {M : Op ι} (p : 0 ≤ M) :
    refund X M (reduce a Q M) = Q.avg (fun u => tr (image a Q u*M*image a Q u*M)) := by
  rw [refund_eq a Q k p,reduce,Grid.avg,Matrix.mul_sum,tr_sum]
  exact sum_congr rfl fun i _ => by rw [Matrix.mul_smul,tr_smul,filter_pair]

/-- Bound least effort using the explicitly constructed common action (eq:embedded). -/
lemma common_upper [Nonempty F] (S : Scan F ι) (k : Exact Q (eig a)) :
    2*least S X ≤ tr (X*X) - Q.avg (fun u => tr (image a Q u * L S (image a Q u))) := by
  refine le_trans (mul_le_mul_of_nonneg_left (least_le S X _ (valid a Q S k))
    (by norm_num : (0:ℝ) ≤ 2)) (le_of_eq ?_)
  simp only [effort_eq _ _ _ a.posSemidef.isHermitian.eq,embedded a Q k (mean_pos _ _ _),
    L_pair,Grid.draw,Grid.sum]

#print axioms embedded
#print axioms common_upper
end Harmonic
end Grove
end MIPStar.GapFormal.ScalePrice
