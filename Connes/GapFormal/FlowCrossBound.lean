import Connes.GapFormal.FlowCross

/-! costreuse.tex. Cost of passing one by a sum of Hilbert--Schmidt squares. -/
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

variable (T X : Op ι) (V : Action F ι)


variable {N Q : Op ι}
omit [DecidableEq ι] in
/-- Bound one mixed trace by a sum of two squared norms (sec:reuse). -/
lemma two_cross (b : Xᴴ = X) (n : Nᴴ = N) (q : Orth Q) (f : N*Q = N)
    (R U : Op ι) (h : Uᴴ = U) :
    2*lam*tr (N*(R*U*X)) ≤
      lam^2 * tr (Q*(R*Rᴴ)) + tr (N*N*(X*(U*U)*X)) := by
  have e : dot (Q*R) (N*X*U) = tr (N*(R*U*X)) := by
    rw [dot_sym,dot,conjTranspose_mul,conjTranspose_mul,h,b,n,
      ← Matrix.mul_assoc U X N,← Matrix.mul_assoc,Matrix.mul_assoc _ N Q,f,
        Matrix.mul_assoc (U*X),rotate (U*X)]
    simp only [Matrix.mul_assoc]
  have y : sqF (N*X*U) = tr (N*N*(X*(U*U)*X)) := by
    rw [sqF,dot,conjTranspose_mul,conjTranspose_mul,h,b,n,← Matrix.mul_assoc U X N,
      Matrix.mul_assoc (U*X),rotate (U*X)]
    simp only [Matrix.mul_assoc]
  have z : sqF (Q*R) = tr (Q*(R*Rᴴ)) := by
    rw [sqF,dot,conjTranspose_mul,q.star,Matrix.mul_assoc,
      ← Matrix.mul_assoc Q,q.sq,rotate Rᴴ,Matrix.mul_assoc]
  have g := sqF_nn (lam • (Q*R)-N*X*U)
  rw [diff,Block.sq_scale,z,y,dot,conjTranspose_smul,star_trivial,Matrix.smul_mul,
    tr_smul,← dot,e] at g
  linarith only [g]

/-- Sum the mixed trace bounds over the common action (sec:reuse). -/
lemma cross_bound (v : Valid V) (b : Xᴴ = X) (n : Nᴴ = N) (q : Orth Q) (f : N*Q = N) :
    2*lam*tr (N*crossOp S X V) ≤
      lam^2 * tr (Q*gamma S X V) + tr (N*N*(X*capOp S V*X)) := by
  have h := sum_mono S (fun x l i =>
    two_cross X b n q f (errorAt S X V x l i) (V x i) (v.herm x i))
  simp only [sumE,sum_add_distrib,← Finset.mul_sum,Draw.add,Draw.scale] at h
  simp only [crossOp,gamma,capOp,agg_r,agg_l,tr_agg,sumE]
  exact h

#print axioms cross_bound
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice
