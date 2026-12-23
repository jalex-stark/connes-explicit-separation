import Connes.HalfGap.Decoder.Names
import Connes.HalfGap.Decoder.Discount
import Connes.HalfGap.Decoder.HalfMismatch
import Connes.HalfGap.Decoder.HiddenSlots
import Connes.HalfGap.Decoder.PaidDensity
import Connes.HalfGap.Decoder.PromptMove
import Connes.HalfGap.Decoder.PromptSpace
import Connes.HalfGap.Decoder.SignBessel
import Connes.HalfGap.Decoder.WordStep
import Connes.HalfGap.Lemmas.LinearMatching
import Connes.HalfGap.Lemmas.SlopeSecantE

/-! costflow.tex eq:Euler. Quadratic coefficient of a fixed auxiliary action. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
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

/-- Compute the full quadratic expansion of effort (eq:Euler). -/
lemma effort_shift (v : Valid V) (Z : Op ι) (t : ℝ) :
    effort S (X+t • Z) V = effort S X V + t^2*effort S Z V +
      t*dot Z (agg S (residue S X V)) := by
  conv_rhs => arg 2; arg 2; rw [dot,agg_l,tr_agg]
  simp only [effort,sumE,error_shift,sq_shift,error_grad S X V v]
  simp only [dot,sum_add_distrib,← Finset.mul_sum,Draw.add,Draw.scale]
  ring

/-- Compute the quadratic expansion of the payoff (sec:flow). -/
lemma payoff_shift (v : Valid V) (a : Tᴴ = T) (Z : Op ι) (t : ℝ) :
    payoff S T (X+t • Z) V = payoff S T X V +
      2*t*dot Z (gradient S T X V) + t^2*payoff S T Z V := by
  have h : (1-T)ᴴ = 1-T := by rw [conjTranspose_sub,conjTranspose_one,a]
  simp only [payoff,left_shift X h,effort_shift S X V v,gradient,dot,Matrix.mul_sub,
    Matrix.mul_smul,tr_sub,tr_smul]
  ring

end Flow
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costflow.tex eq:Euler prior to taking the Hermitian part. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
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
variable {S} {T B : Op ι} {V : Action F ι} (k : Choice S T B V)
local notation "u₀" => (payoff S T B V)
local notation "G₁" => (gradient S T B V)
namespace Choice
include k

/-- Test the first variation at the optimizer against any matrix (eq:Euler). -/
lemma stationary_pair (a : 0 ≤ T) (g : 0 < u₀) (Z : Op ι) :
    dot Z (G₁*B) = dot Z (u₀ • B) := by
  have c : dot (Z*B) G₁ = dot Z (G₁*B) := by
    rw [dot,conjTranspose_mul,k.star,Matrix.mul_assoc,rotate B,Matrix.mul_assoc,dot]
  have f : dot Z (u₀ • B) = u₀ * dot Z B := by rw [dot,Matrix.mul_smul,tr_smul,dot]
  rw [← c,f,← sub_eq_zero]
  apply linear_vanish (b := payoff S T (Z*B) V - u₀*tr (Z*B*Zᴴ))
  intro t
  have e := k.perturb (1+t • Z)
  rw [norm_shift B k.star,k.normalized g,Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul,
    payoff_shift S T B V k.valid a.posSemidef.isHermitian.eq] at e
  linarith only [e]

/-- Deduce the operator stationarity identity by nondegeneracy (eq:Euler). -/
theorem stationary (a : 0 ≤ T) (g : 0 < u₀) : G₁*B = u₀ • B := by
  apply sub_eq_zero.mp
  apply Optimize.frobenius_zero
  have z := k.stationary_pair a g (G₁*B-u₀ • B)
  rw [sqF,dot,Matrix.mul_sub,tr_sub]
  exact sub_eq_zero.mpr z

end Choice
end Flow
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costflow.tex eq:Euler and costreuse.tex. Directional variance
survives the subtraction of any common right action. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 340000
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
variable (T X : Op ι) (V : Action F ι)

/-- Average the discrepancy times its adjoint over all letters (eq:Euler). -/
def gamma := agg S fun x l i => errorAt S X V x l i * (errorAt S X V x l i)ᴴ

/-- The discrepancy operator is positive (eq:Euler). -/
lemma gamma_pos : 0 ≤ gamma S X V := agg_pos S fun _ _ _ => gram_star_nn _

/-- The discrepancy operator covers the directional variance of the input (eq:Euler). -/
theorem gamma_lower : D S (X*Xᴴ) - L S (X*Xᴴ) ≤ gamma S X V := by
  rw [D,L,← m_sub,gamma,agg]
  apply m_mono
  intro x
  simp only [pinch,m_sum,← sum_sub_distrib]
  exact sum_le_sum fun i _ => centered X (S.lines x) (fun l => letter S x l i)
    (X * V x i) fun l => (letter_orth S x l i).star

end Flow
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costflow.tex eq:Euler. Hermitian part of the common-action gradient. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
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
variable (T X : Op ι) (V : Action F ι)

omit [Nonempty F] in
/-- Expand the Hermitian part of one letter contribution (eq:Euler). -/
lemma residue_one (v : Valid V) (b : Xᴴ = X) (x : Point F) (l : Line F) (i : F) :
    residue S X V x l i * X + (residue S X V x l i * X)ᴴ =
      letter S x l i * (X*X) + (X*X)*letter S x l i -
      (letter S x l i * (X*X) * letter S x l i +
        letter S x l i * (X*X) * letter S x l i) +
      (errorAt S X V x l i * (errorAt S X V x l i)ᴴ +
        errorAt S X V x l i * (errorAt S X V x l i)ᴴ) := by
  have p := letter_orth S x l i
  simp only [residue,errorAt,conjTranspose_mul,conjTranspose_sub,p.star,v.herm,b,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc,p.sq]
  simp only [← Matrix.mul_assoc,p.sq]
  abel

/-- Sum the symmetrized residue over the physical measurements (eq:Euler). -/
lemma residue_two (v : Valid V) (b : Xᴴ = X) :
    agg S (residue S X V)*X + (agg S (residue S X V)*X)ᴴ =
    (2:ℝ) • (X*X-D S (X*X)+gamma S X V) := by
  rw [agg_r,agg_star,← agg_add]
  have g : agg S (fun x l i => letter S x l i*(X*X)) = X*X := by
    rw [← agg_r,agg_letter,Matrix.one_mul]
  have f : agg S (fun x l i => X*X*letter S x l i) = X*X := by
    rw [← agg_l,agg_letter,Matrix.mul_one]
  simp only [agg] at g f
  simp only [agg,Pi.add_apply,residue_one S X V v b,sum_add_distrib,sum_sub_distrib,
    m_add,m_sub,g,f,gamma]
  change X*X+X*X-(D S (X*X)+D S (X*X)) + (gamma S X V + gamma S X V) = _
  rw [two_smul]
  abel

end Flow
end Grove
end MIPStar.GapFormal.Dim17
end

/-! The operator Euler identity in costflow.tex eq:Euler. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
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
variable {S} {T B : Op ι} {V : Action F ι} (k : Choice S T B V)
local notation "u₀" => (payoff S T B V)
local notation "R₁" => (B*B - D S (B*B) + gamma S B V)

include k in
/-- Express the operator Euler equation using the discrepancy and pinching terms (eq:Euler). -/
theorem Choice.euler (a : 0 ≤ T) (g : 0 < u₀) :
    (1-T)*(B*B)+(B*B)*(1-T) = (2*u₀) • B + lam • R₁ := by
  have e := congrArg (fun X : Op ι => X + Xᴴ) (k.stationary a g)
  dsimp only [gradient] at e
  rw [Matrix.sub_mul,Matrix.smul_mul,conjTranspose_sub,conjTranspose_smul,
    star_trivial,conjTranspose_mul,conjTranspose_mul,conjTranspose_sub,conjTranspose_one,
    a.posSemidef.isHermitian.eq,k.star,conjTranspose_smul,star_trivial,k.star,
    Matrix.mul_assoc (1-T) B B,← Matrix.mul_assoc B B (1-T)] at e
  rw [sub_add_sub_comm,← smul_add,residue_two S B V k.valid k.star,smul_smul,
    div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at e
  rw [sub_eq_iff_eq_add] at e
  rw [e,← add_smul,← two_mul]

end Flow
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costreuse.tex, cost of passing one. Unsymmetrized first variation. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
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
variable (T X : Op ι) (V : Action F ι)

/-- Average sum of squares of the common auxiliary action (sec:reuse). -/
def capOp := agg S fun x _ i => V x i * V x i

/-- Mixed term of the discrepancy and the common action (sec:reuse). -/
def crossOp := agg S fun x l i => errorAt S X V x l i * V x i * X

/-- The averaged sum of squares is at most the identity (sec:reuse). -/
lemma cap_le (v : Valid V) : capOp S V ≤ 1 := by
  simp only [capOp,agg,m_const]
  exact mix_le (Pts).pos (Pts).total _ v.square

omit [Nonempty F] in
/-- Separate the auxiliary square and cross term for one letter (sec:reuse). -/
lemma cross_one (x : Point F) (l : Line F) (i : F) :
    residue S X V x l i * X =
      letter S x l i * (X*X) - X * (V x i * V x i) * X -
      (errorAt S X V x l i * V x i * X + errorAt S X V x l i * V x i * X) := by
  simp only [residue,errorAt,Matrix.sub_mul,Matrix.mul_sub,← Matrix.mul_assoc,
    (letter_orth S x l i).sq]
  abel

/-- Collect the unsymmetrized terms in the first variation (sec:reuse). -/
lemma cross_id :
    agg S (residue S X V)*X = X*(1-capOp S V)*X - (crossOp S X V + crossOp S X V) := by
  have h : agg S (fun x l i => letter S x l i * (X*X)) = X*X := by
    rw [← agg_r,agg_letter,Matrix.one_mul]
  rw [agg_r,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,capOp,agg_l,agg_r]
  simp only [agg] at h
  simp only [agg,cross_one,sum_add_distrib,sum_sub_distrib,m_sub,m_add,h,crossOp]

end Flow
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costreuse.tex. Cost of passing one by a sum of Hilbert--Schmidt squares. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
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
variable (T X : Op ι) (V : Action F ι)
variable {N Q : Op ι}

/-- Sum the mixed trace bounds over the common action (sec:reuse). -/
lemma cross_bound (v : Valid V) (b : Xᴴ = X) (n : Nᴴ = N) (q : Orth Q) (f : N*Q = N) :
    2*lam*tr (N*crossOp S X V) ≤
      lam^2 * tr (Q*gamma S X V) + tr (N*N*(X*capOp S V*X)) := by
  have h := sum_mono S (fun x l i =>
    two_cross X b n q f (errorAt S X V x l i) (V x i) (v.herm x i))
  simp only [sumE,sum_add_distrib,← Finset.mul_sum,Draw.add,Draw.scale] at h
  simp only [crossOp,gamma,capOp,agg_r,agg_l,tr_agg,sumE]
  exact h

end Flow
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costreuse.tex. Price of moving the penalty beyond the identity. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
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
variable {S} {T B : Op ι} {V : Action F ι} (k : Choice S T B V)
local notation "u₀" => (payoff S T B V)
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

end Choice
end Flow
end Grove
end MIPStar.GapFormal.Dim17
end

/-! The spectral part of the cost of passing one in costreuse.tex. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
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
variable {S} {T B : Op ι} {V : Action F ι} (k : Choice S T B V)
local notation "u₀" => (payoff S T B V)
open BridgeLift

include k in
/-- Apply the discrepancy estimate to the actual spectral excess (sec:reuse). -/
theorem Choice.excess_bound (a : 0 ≤ T) (g : 0 < u₀) :
    tr (fc a excess * fc a excess * (B*B)) ≤ lam^2*tr (T*gamma S B V) :=
  k.pass a g (excess_pos a) (excess_eq a) (above_orth a) (excess_support a) (above_le a)

end Flow
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costflow.tex eq:cubicgain and costreuse.tex.
The Euler identity tested against a positive price or penalty. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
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
variable {S} {T B : Op ι} {V : Action F ι} (k : Choice S T B V)
local notation "u₀" => (payoff S T B V)

include k in
/-- Test the Euler identity against a commuting weight (eq:cubicgain). -/
theorem Choice.pair (a : 0 ≤ T) (g : 0 < u₀) {P : Op ι} (p : 0 ≤ P) :
    tr (P*((1-T)*(B*B))) = u₀*tr (P*B) +
      lam/2*(tr (P*(B*B - D S (B*B))) + tr (P*gamma S B V)) := by
  have e := congrArg (fun Y : Op ι => tr (P*Y)) (k.euler a g)
  dsimp only at e
  have b : (B*B)ᴴ = B*B := by rw [conjTranspose_mul,k.star]
  have t : (1-T)ᴴ = 1-T := by rw [conjTranspose_sub,conjTranspose_one,a.posSemidef.isHermitian.eq]
  simp only [Matrix.mul_add,Matrix.mul_smul,tr_add,tr_smul,
    tr_flip p.posSemidef.isHermitian.eq b t] at e
  linarith only [e]

/-- Recover the original charge from the discounted price operator (eq:cubicgain). -/
lemma price_identity (S : Scan F ι) (K : Op ι) :
    f₀ • Ramp.priceOp S K - (lam/2) • L S (Ramp.priceOp S K) = K := by
  have h := congrArg (fun X : Op ι => f₀ • X)
    (show step S (Ramp.priceOp S K) = (1/f₀) • K by
      rw [Ramp.price_eq,map_smul,step_resol])
  dsimp only at h
  rw [step_eq,smul_sub,smul_smul,smul_smul,
    show f₀*α = lam/2 by norm_num [f₀,α,ν,Fee.d,lam,β],
    show f₀*(1/f₀) = 1 by norm_num [f₀,lam,β],one_smul] at h
  exact h

end Flow
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costreuse.tex, the retained second square in eq:returnflow. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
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
variable {S} {T B : Op ι} {V : Action F ι} (k : Choice S T B V)
local notation "u₀" => (payoff S T B V)
open Ramp
variable {K : Op ι}
local notation "P₁" => (priceOp S K)

/-- Move the price identity into a trace pairing (eq:returnflow). -/
lemma price_pair (S : Scan F ι) (K Y : Op ι) :
    tr (K*Y) = f₀*tr (priceOp S K*Y) - lam/2*tr (priceOp S K*L S Y) := by
  conv_lhs => rw [← price_identity S K]
  rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,tr_sub,tr_smul,tr_smul,L_trace]

include k in
/-- Use the optimizer equation to retain the second price term (eq:returnflow). -/
theorem Choice.price (a : 0 ≤ T) (g : 0 < u₀) (h : 0 ≤ K) :
    tr (K*(B*B)) + u₀*tr (P₁*B) ≤ tr (P₁*((β • (1:Op ι)-T)*(B*B))) := by
  have p := price_pos S h
  have l := bound_right (gamma_lower S B V) p
  rw [k.star,Matrix.mul_sub,tr_sub] at l
  have e := k.pair a g p
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_sub,tr_sub,tr_sub] at e
  rw [price_pair S K,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_sub,
    Matrix.mul_smul,tr_sub,tr_smul,f₀]
  linarith only [e,mul_le_mul_of_nonneg_left l lam_pos.le]

end Flow
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costreuse.tex eq:returnflow. Local cubic charge with the positive-part correction. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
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
variable {S} {T B : Op ι} {V : Action F ι} (k : Choice S T B V)
local notation "u₀" => (payoff S T B V)
open Penalty

include k in
/-- Test the optimizer equation with the cubic weight (eq:returnflow). -/
lemma Choice.cubic_pair (a : 0 ≤ T) (g : 0 < u₀) :
    tr ((1-T)*(1-T)*(B*B)) + tr (fc a excess * fc a excess * (B*B))/(2*lam) ≤
      tr ((1-T)*(B*B)) - lam/2*tr (T*(B*B - D S (B*B))) := by
  have e := k.pair a g a
  rw [Matrix.sub_mul 1 T (1-T),Matrix.one_mul,Matrix.sub_mul,Matrix.mul_assoc T,tr_sub]
  have c := k.excess_bound a g
  have p := mul_nonneg g.le (positive_pair a k.pos)
  norm_num [lam] at e c p ⊢
  linarith only [e,c,p]

include k in
/-- Bound the local cubic charge including the cost above one (eq:returnflow). -/
theorem Choice.cubic (a : 0 ≤ T) (g : 0 < u₀) :
    tr (fc a toll * (B*B)) ≤ tr ((1-T)*(B*B)) -
      (1-z)*lam/2*tr (T*(B*B-D S (B*B))) := by
  simp only [toll_eq,Matrix.add_mul,Matrix.smul_mul,tr_add,tr_smul]
  have e := k.cubic_pair a g
  norm_num [lam,z] at e ⊢
  linarith only [e]

end Flow
end Grove
end MIPStar.GapFormal.Dim17
end
