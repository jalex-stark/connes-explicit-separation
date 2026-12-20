import Connes.GapFormal.FlowPerturb

/-! costflow.tex eq:Euler. Quadratic coefficient of a fixed auxiliary action. -/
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

/-- Contribution of one letter discrepancy to the gradient (eq:Euler). -/
def residue (x : Point F) (l : Line F) (i : F) :=
  letter S x l i * errorAt S X V x l i - errorAt S X V x l i * V x i

/-- Half gradient of the payoff at fixed auxiliary action (eq:Euler). -/
def gradient := (1-T)*X - (lam/2) • agg S (residue S X V)

omit [Nonempty F] in
/-- A linear perturbation gives the corresponding linear change in error (eq:Euler). -/
lemma error_shift (Z : Op ι) (t : ℝ) (x : Point F) (l : Line F) (i : F) :
    errorAt S (X+t • Z) V x l i =
      errorAt S X V x l i + t • errorAt S Z V x l i := by
  simp only [errorAt,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,smul_sub]
  abel

omit [Nonempty F] in
/-- Move the linearized discrepancy to the gradient in the inner product (eq:Euler). -/
lemma error_grad (v : Valid V) (Z : Op ι) (x : Point F) (l : Line F) (i : F) :
    dot (errorAt S Z V x l i) (errorAt S X V x l i) = dot Z (residue S X V x l i) := by
  conv_lhs => arg 1; unfold errorAt
  simp only [residue,dot,conjTranspose_sub,conjTranspose_mul,v.herm,
    (letter_orth S x l i).star,Matrix.sub_mul,Matrix.mul_sub,tr_sub]
  rw [rotate (V x i * Zᴴ),← Matrix.mul_assoc _ (V x i),rotate _ Zᴴ,Matrix.mul_assoc]

omit [DecidableEq ι] in
/-- Expand the squared norm of a perturbed matrix (eq:Euler). -/
lemma sq_shift (U W : Op ι) (t : ℝ) :
    sqF (U+t • W) = sqF U + t^2*sqF W + 2*t*dot W U := by
  rw [plus,Block.sq_scale,dot_sym,dot,conjTranspose_smul,star_trivial,Matrix.smul_mul,
    tr_smul,dot]
  ring

/-- Compute the full quadratic expansion of effort (eq:Euler). -/
lemma effort_shift (v : Valid V) (Z : Op ι) (t : ℝ) :
    effort S (X+t • Z) V = effort S X V + t^2*effort S Z V +
      t*dot Z (agg S (residue S X V)) := by
  conv_rhs => arg 2; arg 2; rw [dot,agg_l,tr_agg]
  simp only [effort,sumE,error_shift,sq_shift,error_grad S X V v]
  simp only [dot,sum_add_distrib,← Finset.mul_sum,Draw.add,Draw.scale]
  ring

#print axioms effort_shift
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice
