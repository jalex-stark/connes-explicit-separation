import Connes.GapFormal.FlowSlope

/-! The two quadratic forms in the perturbation estimate of costflow.tex. -/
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

omit [DecidableEq ι] in
/-- Express the reward cross term by a matrix inner product (sec:flow). -/
lemma pair_cross {A : Op ι} (a : Aᴴ = A) (Z : Op ι) :
    tr (A*(Z*Xᴴ)) = dot Z (A*X) := by
  rw [dot_sym,dot,conjTranspose_mul,a,← Matrix.mul_assoc,rotate (A*Z),← Matrix.mul_assoc]

omit [DecidableEq ι] in
/-- Expand the trace reward along a perturbation (sec:flow). -/
lemma left_shift {A : Op ι} (a : Aᴴ = A) (Z : Op ι) (t : ℝ) :
    tr (A*((X+t • Z)*(X+t • Z)ᴴ)) =
      tr (A*(X*Xᴴ)) + 2*t*dot Z (A*X) + t^2*tr (A*(Z*Zᴴ)) := by
  have g : tr (A*(X*Zᴴ)) = dot Z (A*X) := by
    rw [← Matrix.mul_assoc,rotate]; rfl
  simp only [conjTranspose_add,conjTranspose_smul,star_trivial,Matrix.add_mul,
    Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,tr_add,tr_smul,pair_cross X a Z,g]
  ring

/-- Compute the quadratic expansion of the payoff (sec:flow). -/
lemma payoff_shift (v : Valid V) (a : Tᴴ = T) (Z : Op ι) (t : ℝ) :
    payoff S T (X+t • Z) V = payoff S T X V +
      2*t*dot Z (gradient S T X V) + t^2*payoff S T Z V := by
  have h : (1-T)ᴴ = 1-T := by rw [conjTranspose_sub,conjTranspose_one,a]
  simp only [payoff,left_shift X h,effort_shift S X V v,gradient,dot,Matrix.mul_sub,
    Matrix.mul_smul,tr_sub,tr_smul]
  ring

/-- Compute the quadratic expansion of the perturbed normalization (sec:flow). -/
lemma norm_shift (a : Xᴴ = X) (Z : Op ι) (t : ℝ) :
    tr ((1+t • Z)*X*(1+t • Z)ᴴ) =
      tr X + 2*t*dot Z X + t^2*tr (Z*X*Zᴴ) := by
  have h : tr (Z*X) = dot Z X := by rw [dot_sym,dot,a,rotate]
  have e : tr (X*Zᴴ) = dot Z X := rotate _ _
  simp only [conjTranspose_add,conjTranspose_smul,star_trivial,Matrix.add_mul,
    Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,conjTranspose_one,
    Matrix.one_mul,Matrix.mul_one,tr_add,tr_smul,h,e]
  ring

/-- A quadratic inequality valid for both signs forces the linear term to vanish (sec:flow). -/
lemma linear_vanish {a b : ℝ} (h : ∀ t : ℝ, 2*t*a + t^2*b ≤ 0) : a = 0 := by
  have w := h (a/(1+|b|))
  have d : 0 < 1+|b| := by positivity
  field_simp at w
  by_contra f
  have e : 0 < 2*(1+|b|)+b := by linarith [neg_le_abs b,abs_nonneg b]
  linarith only [mul_pos (sq_pos_of_ne_zero f) e,w]

#print axioms payoff_shift
#print axioms norm_shift
#print axioms linear_vanish
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice
