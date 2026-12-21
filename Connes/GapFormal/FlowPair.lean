import Connes.GapFormal.FlowStationary

/-! costflow.tex eq:Euler and costreuse.tex. Directional variance
survives the subtraction of any common right action. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq

section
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
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

variable (T X : Op ι) (V : Action F ι)

/-- Average the discrepancy times its adjoint over all letters. -/
def gamma := agg S fun x l i => errorAt S X V x l i * (errorAt S X V x l i)ᴴ

/-- The discrepancy operator is positive. -/
lemma gamma_pos : 0 ≤ gamma S X V := agg_pos S fun _ _ _ => gram_star_nn _

/-- Its trace is twice the mean effort. -/
lemma gamma_trace : tr (gamma S X V) = 2*effort S X V := by
  rw [gamma,tr_agg,effort,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  apply congrArg (sumE S)
  funext x l i
  exact rotate _ _

omit [DecidableEq ι] in
/-- Subtracting any common action costs at least the centered variance. -/
lemma centered (p : Draw A) (U : A → Op ι) (Y : Op ι) (h : ∀ i, (U i)ᴴ = U i) :
    mix p.w (fun i => U i * (X*Xᴴ) * U i) -
      mix p.w U * (X*Xᴴ) * mix p.w U ≤
      mix p.w (fun i => (U i*X-Y)*(U i*X-Y)ᴴ) := by
  have e := gram_star_nn (mix p.w U*X-Y)
  simp only [conjTranspose_sub,conjTranspose_mul,h,m_herm p U h,Matrix.sub_mul,
    Matrix.mul_sub,m_sub,m_left,m_right,m_const] at e ⊢
  simp only [Matrix.mul_assoc] at e ⊢
  rw [← sub_nonneg]
  convert e using 1
  abel

/-- The discrepancy operator covers the directional variance of the input. -/
theorem gamma_lower : D S (X*Xᴴ) - L S (X*Xᴴ) ≤ gamma S X V := by
  rw [D,L,← m_sub,gamma,agg]
  apply m_mono
  intro x
  simp only [pinch,m_sum,← sum_sub_distrib]
  exact sum_le_sum fun i _ => centered X (S.lines x) (fun l => letter S x l i)
    (X * V x i) fun l => (letter_orth S x l i).star

end Flow
end Grove
end

/-! costflow.tex eq:Euler. Hermitian part of the common-action gradient. -/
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

section
variable (T X : Op ι) (V : Action F ι)

omit [Nonempty F] in
/-- Expand the Hermitian part of one letter contribution. -/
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

/-- Sum the symmetrized residue over the physical measurements. -/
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

end

/-! The operator Euler identity in costflow.tex eq:Euler. -/
section
variable {S} {T B : Op ι} {V : Action F ι} (k : Choice S T B V)
local notation "u₀" => (payoff S T B V)
local notation "G₁" => (gradient S T B V)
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

end

/-! costreuse.tex, cost of passing one. Unsymmetrized first variation (sec:reuse). -/
section
variable (T X : Op ι) (V : Action F ι)

section

/-- Average sum of squares of the common auxiliary action. -/
def capOp := agg S fun x _ i => V x i * V x i
/-- Mixed term of the discrepancy and the common action. -/
def crossOp := agg S fun x l i => errorAt S X V x l i * V x i * X

/-- The averaged sum of squares is at most the identity. -/
lemma cap_le (v : Valid V) : capOp S V ≤ 1 := by
  simp only [capOp,agg,m_const]
  exact mix_le (Pts).pos (Pts).total _ v.square

omit [Nonempty F] in
/-- Separate the auxiliary square and cross term for one letter. -/
lemma cross_one (x : Point F) (l : Line F) (i : F) :
    residue S X V x l i * X =
      letter S x l i * (X*X) - X * (V x i * V x i) * X -
      (errorAt S X V x l i * V x i * X + errorAt S X V x l i * V x i * X) := by
  simp only [residue,errorAt,Matrix.sub_mul,Matrix.mul_sub,← Matrix.mul_assoc,
    (letter_orth S x l i).sq]
  abel

/-- Collect the unsymmetrized terms in the first variation. -/
lemma cross_id :
    agg S (residue S X V)*X = X*(1-capOp S V)*X - (crossOp S X V + crossOp S X V) := by
  have h : agg S (fun x l i => letter S x l i * (X*X)) = X*X := by
    rw [← agg_r,agg_letter,Matrix.one_mul]
  rw [agg_r,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,capOp,agg_l,agg_r]
  simp only [agg] at h
  simp only [agg,cross_one,sum_add_distrib,sum_sub_distrib,m_sub,m_add,h,crossOp]

end

/-! costreuse.tex. Cost of passing one by a sum of Hilbert--Schmidt squares. -/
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

end

/-! Price of moving the penalty beyond the identity (sec:reuse). -/
variable {S} {T B : Op ι} {V : Action F ι} (k : Choice S T B V)
local notation "u₀" => (payoff S T B V)
local notation "G₁" => (gradient S T B V)

namespace Choice

include k

/-- Rewrite the unsymmetrized Euler equation using the cross term. -/
lemma unsym (a : 0 ≤ T) (g : 0 < u₀) :
    (1-T)*(B*B) = u₀ • B + (lam/2) • (B*(1-capOp S V)*B) -
      lam • crossOp S B V := by
  have h := k.stationary a g
  rw [gradient,Matrix.sub_mul,Matrix.smul_mul,cross_id,Matrix.mul_assoc (1-T),
    sub_eq_iff_eq_add] at h
  rw [h]
  module

/-- Control the squared excess against the optimizer by the cross trace. -/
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

/-- Pay for the squared excess from the weighted discrepancy. -/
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

/-! The spectral part of the cost of passing one in costreuse.tex (sec:reuse). -/
section
open BridgeLift

/-- Positive part of the amount above one. -/
def excess (s : ℝ) := max (s-1) 0

/-- Indicator of the spectral region strictly above one. -/
def above (s : ℝ) : ℝ := if 1 < s then 1 else 0

/-- The positive excess gives a positive operator. -/
lemma excess_pos (a : 0 ≤ T) : 0 ≤ fc a excess := by
  rw [← map_zero (fc a)]
  exact fc_le a fun i => le_max_right _ _

/-- The excess times the complement equals minus its square. -/
lemma excess_eq (a : 0 ≤ T) :
    fc a excess * (1-T) = -(fc a excess*fc a excess) := by
  have e : excess * (1-id : ℝ → ℝ) = -(excess*excess) := by
    funext s
    change max (s-1) 0 * (1-s) = -(max (s-1) 0*max (s-1) 0)
    rw [show 1-s = -(s-1) by ring]
    rcases le_total (s-1) 0 with h|h
    · simp [max_eq_right h]
    · rw [max_eq_left h,mul_neg]
  simpa only [map_mul,map_neg,map_sub,map_one,fc_id] using congrArg (fc a) e

/-- The region above one defines an orthogonal projection. -/
lemma above_orth (a : 0 ≤ T) : Orth (fc a above) := by
  refine ⟨fc_herm _ _,?_⟩
  rw [← map_mul]
  apply congrArg
  funext s
  simp only [Pi.mul_apply,above]
  split <;> norm_num

/-- The projection above one supports the entire excess. -/
lemma excess_support (a : 0 ≤ T) : fc a excess * fc a above = fc a excess := by
  rw [← map_mul]
  apply congrArg
  funext s
  simp only [Pi.mul_apply,above,excess]
  split
  · exact mul_one _
  · next h => simp [max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]

/-- The positive operator dominates its projection above one. -/
lemma above_le (a : 0 ≤ T) : fc a above ≤ T := by
  refine le_trans ?_ (fc_id a).le
  apply fc_le
  intro i
  change above (eig a i) ≤ eig a i
  unfold above
  split
  · next h => exact h.le
  · exact eig_nonneg a i

include k in
/-- Apply the discrepancy estimate to the actual spectral excess. -/
theorem Choice.excess_bound (a : 0 ≤ T) (g : 0 < u₀) :
    tr (fc a excess * fc a excess * (B*B)) ≤ lam^2*tr (T*gamma S B V) :=
  k.pass a g (excess_pos a) (excess_eq a) (above_orth a) (excess_support a) (above_le a)

end

/-! costflow.tex eq:cubicgain and costreuse.tex.
The Euler identity tested against a positive price or penalty. -/

omit [DecidableEq ι] in
/-- Interchange the two trace orders under the stated symmetry conditions. -/
lemma tr_flip {X Y Z : Op ι} (x : Xᴴ = X) (y : Yᴴ = Y) (z : Zᴴ = Z) :
    tr (X*(Y*Z)) = tr (X*(Z*Y)) := by
  rw [← star_tr (X*(Y*Z)),conjTranspose_mul,conjTranspose_mul,x,y,z,rotate]

omit [DecidableEq ι] in
/-- The square of a Hermitian operator is positive. -/
lemma square_pos {X : Op ι} (h : Xᴴ = X) : 0 ≤ X*X := by
  simpa only [h] using gram_nn X

include k in
/-- Test the Euler identity against a commuting weight. -/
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

/-- Recover the original charge from the discounted price operator. -/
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

end MIPStar.GapFormal.ScalePrice
