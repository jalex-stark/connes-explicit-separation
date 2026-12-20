import Connes.GapFormal.FlowCrossBound

/-! costreuse.tex. Price of moving the penalty beyond the identity. -/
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

variable [Nonempty F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

variable {S} {T B : Op ι} {V : Action F ι} (k : Choice S T B V)
local notation "u₀" => (payoff S T B V)
local notation "G₁" => (gradient S T B V)

namespace Choice
include k

/-- Rewrite the unsymmetrized Euler equation using the cross term (sec:reuse). -/
lemma unsym (a : 0 ≤ T) (g : 0 < u₀) :
    (1-T)*(B*B) = u₀ • B + (lam/2) • (B*(1-capOp S V)*B) -
      lam • crossOp S B V := by
  have h := k.stationary a g
  rw [gradient,Matrix.sub_mul,Matrix.smul_mul,cross_id,Matrix.mul_assoc (1-T),
    sub_eq_iff_eq_add] at h
  rw [h]
  module

/-- Control the squared excess against the optimizer by the cross trace (sec:reuse). -/
lemma pass_cross (a : 0 ≤ T) (g : 0 < u₀) {N : Op ι} (n : 0 ≤ N)
    (r : N*(1-T) = -(N*N)) :
    tr (N*N*(B*B)) ≤ lam*tr (N*crossOp S B V) := by
  have h := congrArg (fun Y : Op ι => tr (N*Y)) (k.unsym a g)
  dsimp only at h
  rw [← Matrix.mul_assoc,r,Matrix.neg_mul,Matrix.mul_sub,Matrix.mul_add,Matrix.mul_smul,
    Matrix.mul_smul,Matrix.mul_smul,tr_sub,tr_add,tr_smul,tr_smul,tr_smul] at h
  have j : ∀ X : Op ι, tr (-X) = -tr X := by intro X; simp [tr]
  rw [j] at h
  have c := ((sub_nonneg.mpr (cap_le S V k.valid)).posSemidef.mul_mul_conjTranspose_same B).nonneg
  rw [k.star] at c
  linarith only [h,mul_nonneg g.le (positive_pair n k.pos),
    mul_nonneg lam_pos.le (positive_pair n c)]

/-- Pay for the squared excess from the weighted discrepancy (sec:reuse). -/
theorem pass (a : 0 ≤ T) (g : 0 < u₀) {N Q : Op ι} (n : 0 ≤ N)
    (r : N*(1-T) = -(N*N)) (q : Orth Q) (f : N*Q = N) (p : Q ≤ T) :
    tr (N*N*(B*B)) ≤ lam^2*tr (T*gamma S B V) := by
  have h := cross_bound S B V k.valid k.star n.posSemidef.isHermitian.eq q f
  have c := pull_le (cap_le S V k.valid) B
  rw [k.star,Matrix.mul_one] at c
  have w := gram_nn N
  rw [n.posSemidef.isHermitian.eq] at w
  linarith only [h,k.pass_cross a g n r,bound_right c w,
    mul_le_mul_of_nonneg_left (bound_left p (gamma_pos S B V)) (sq_nonneg lam)]

#print axioms unsym
#print axioms pass
end Choice
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice
