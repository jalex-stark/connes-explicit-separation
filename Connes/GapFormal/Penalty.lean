import Connes.GapFormal.Entropy

/-! Dinur/paper/costexpose.tex, lem:exposed. Scalar weight for the projected
difference after compactifying the resolvent parameter. The endpoint b = 0
gives the separate projected estimate. -/
noncomputable section
namespace MIPStar.GapFormal.Image

section
open Set MeasureTheory Connes.Dinur.BridgeLift

section
set_option maxHeartbeats 800000

/-- Pay a times the entropy remainder for b times the full displacement plus a multiple of the
part in the image. -/
structure Penalty where
  a : ℝ
  b : ℝ
  hb : 0 ≤ b
  ha : b < a

namespace Penalty
variable (c : Penalty)

/-- The sharp coefficient of the quadratic term in the dual estimate. -/
def fee : ℝ :=
  if c.b = 0 then 1/(2*c.a) else
    (c.a * Real.log (c.a/(c.a-c.b)) - c.b) / c.b^2

/-- Scalar penalty on the projected fraction of a resolvent block. -/
def value (s : ℝ) := s / (c.a - c.b * s)

/-- The penalty denominator stays positive up to fraction one. -/
lemma positive (s : ℝ) (hs : s ≤ 1) : 0 < c.a - c.b * s :=
  sub_pos.mpr ((mul_le_of_le_one_right c.hb hs).trans_lt c.ha)

/-- Primitive of the scalar penalty including the case of zero slope. -/
private def primitive (s : ℝ) :=
  if c.b = 0 then s^2/(2*c.a)
  else (-c.a * Real.log (c.a-c.b*s) - c.b*s)/c.b^2

/-- Differentiate the primitive on the integration interval. -/
private lemma deriv (s : ℝ) (hs : s ≤ 1) :
    HasDerivAt c.primitive (c.value s) s := by
  have ha := c.hb.trans_lt c.ha
  unfold primitive value
  by_cases h : c.b = 0
  · simp only [h, if_true, zero_mul, sub_zero]
    convert ((hasDerivAt_id' s).pow 2).div_const (2*c.a) using 1
    norm_num
    field_simp
  · simp only [if_neg h]
    have hb := (hasDerivAt_id' s).const_mul c.b
    have ld := (hb.const_sub c.a).log (c.positive s hs).ne'
    convert (((ld.const_mul (-c.a)).sub hb).div_const (c.b^2)) using 1
    have hn := (c.positive s hs).ne'
    field_simp [hn]
    linear_combination -(mul_inv_cancel₀ hn)

/-- The endpoint difference is the advertised fee. -/
private lemma endpoints : c.primitive 1 - c.primitive 0 = c.fee := by
  have ha := c.hb.trans_lt c.ha
  have hk := sub_pos.mpr c.ha
  by_cases h : c.b = 0
  · simp [primitive,fee,h]
  · simp only [primitive,fee,if_neg h,Real.log_div ha.ne' hk.ne',mul_one,mul_zero,sub_zero]
    ring

/-- Resolvent contraction eigenvalue. -/
def part (p x : ℝ) := p * rat p x

/-- Contribution of one eigenvalue at a quadrature node. -/
def entry (p x : ℝ) := (x * rat p x)^2 * c.value (part p x)

variable {x u : ℝ}

/-- The compactified resolvent denominator is positive at positive eigenvalues. -/
lemma denom (hx : 0 < x) (hu : u ∈ Icc (0 : ℝ) 1) :
    0 < (1-u^2)*x + u^2 := by
  by_cases h : u = 0
  · simpa [h] using hx
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by nlinarith [hu.1,hu.2]) hx.le)
    (sq_pos_of_ne_zero h)

/-- The shrinkage fraction is at most one. -/
lemma part_le {p : ℝ} (hx : 0 ≤ x) (hp : p ∈ Icc (0:ℝ) 1)
    (h : 0 < (1-p)*x+p) : part p x ≤ 1 := by
  rw [part,rat,← div_eq_mul_inv,div_le_one h]
  exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hp.2) hx)

/-- The squared change of variable keeps the fraction at most one. -/
lemma compact_le (hx : 0 < x) (hu : u ∈ Icc (0:ℝ) 1) : part (u^2) x ≤ 1 :=
  part_le hx.le ⟨sq_nonneg _,by nlinarith [hu.1,hu.2]⟩ (denom hx hu)

/-- The transformed price integrand is continuous on the closed unit interval. -/
lemma continuous (hx : 0 < x) :
    ContinuousOn (fun u => 2*u*c.entry (u^2) x) (Icc (0:ℝ) 1) := by
  have h : ContinuousOn (fun u => rat (u^2) x) (Icc (0:ℝ) 1) := by
    unfold rat
    exact ContinuousOn.inv₀ (by fun_prop) fun _ hu => (denom hx hu).ne'
  have k : ContinuousOn (fun u => part (u^2) x) (Icc (0:ℝ) 1) :=
    ContinuousOn.mul (by fun_prop) h
  exact ContinuousOn.mul (by fun_prop) ((continuousOn_const.mul h).pow 2 |>.mul
    (k.div (continuousOn_const.sub (continuousOn_const.mul k))
      (fun _ hu => (c.positive _ (compact_le hx hu)).ne')))

/-- Differentiate the transformed resolvent term. -/
private lemma part_deriv (hx : 0 < x) (hu : u ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun u => part (u^2) x) (2*u*x*(rat (u^2) x)^2) u := by
  have hs := (hasDerivAt_id' u).pow 2
  have hn := (denom hx hu).ne'
  have ht := ((hs.const_sub 1).mul_const x).add hs
  simp only [part,rat,← div_eq_mul_inv]
  convert hs.div ht hn using 1
  simp only [Pi.pow_apply, Pi.add_apply]
  field_simp
  ring

/-- Integral of the image coefficient, including the separate b = 0 case. Use the substitution s
= p / ((1-p)x+p) in its antiderivative form. -/
theorem integral (hx : 0 < x) :
    (∫ u in (0:ℝ)..1, 2*u*c.entry (u^2) x) = x*c.fee := by
  let F := fun u => x * c.primitive (part (u^2) x)
  have hd (u) (hu : u ∈ uIcc (0:ℝ) 1) : HasDerivAt F (2*u*c.entry (u^2) x) u := by
    rw [uIcc_of_le zero_le_one] at hu
    convert ((c.deriv _ (compact_le hx hu)).comp u (part_deriv hx hu)).const_mul x using 1
    unfold entry
    ring
  have hi := (c.continuous hx).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, ← c.endpoints, mul_sub]
  simp only [F,part,rat,one_pow,one_mul,sub_self,zero_mul,zero_add,inv_one,
    zero_pow (by decide : (2:ℕ) ≠ 0)]

/-- The full one-parameter inequality, in the paper's c,λ notation. -/
def joint (d : ℝ) (hd : 1 < d) : Penalty := ⟨d,1,zero_le_one,hd⟩

/-- The individual image estimate costs half of D. -/
def projected : Penalty := ⟨1,0,le_rfl,zero_lt_one⟩

/-- The individual image price integrates to one half. -/
lemma half : projected.fee = 1/2 := by norm_num [fee,projected]

/-- Compute the joint fee as a logarithmic function of its dual parameter. -/
lemma joint_fee (d : ℝ) (hd : 1 < d) :
    (joint d hd).fee = d*Real.log (d/(d-1))-1 := by simp [fee,joint]

end Penalty

end

/-! Exact common positive quadrature
for the Gram, the entropy and every image price used in one proof. -/
set_option maxHeartbeats 900000

variable {κ J : Type}

/-- A simultaneous rule on any prescribed finite list of penalties. -/
structure ImageRule (s : κ → ℝ) (price : J → Penalty) extends EntropyRule s where
  image : ∀ k i, 0 ≤ s i →
    (∑ j, w j * (price k).entry (p j) (s i)) = s i * (price k).fee

/-- The nodes are shared across all questions, not chosen anew per effect. -/
theorem image_rule [Fintype κ] [Fintype J] (s : κ → ℝ) (price : J → Penalty) :
    Nonempty (ImageRule s price) := by
  classical
  let d : κ → ℝ := fun i => if 0 < s i then s i else 1
  have hp (i : κ) : 0 < d i := by unfold d; split <;> positivity
  let f : ℝ → (Bool ⊕ J) × κ → ℝ := fun u i => Sum.elim
    (fun b => resolventKernel b (d i.2) u)
    (fun k => 2*u*(price k).entry (u^2) (d i.2)) i.1
  have hc : ContinuousOn f (Icc (0 : ℝ) 1) := by
    apply continuousOn_pi.mpr
    rintro ⟨b|k,i⟩
    · exact resolventKernel_continuous b (hp i)
    · exact (price k).continuous (hp i)
  obtain ⟨n, w, x, hw, hx, hi⟩ := finite_integral f hc
  let p : Fin n → ℝ := fun j => if x j = 0 then 1 else x j ^ 2
  refine ⟨⟨⟨⟨n, p, fun j => w j * (2 * x j), ?_, ?_, ?_⟩, ?_⟩, ?_⟩⟩
  · intro j
    unfold p
    split
    · exact ⟨zero_lt_one, le_rfl⟩
    · rename_i hj
      exact ⟨sq_pos_of_ne_zero hj, by nlinarith [(hx j).1, (hx j).2]⟩
  · intro j
    exact mul_nonneg (hw j) (mul_nonneg (by norm_num) (hx j).1)
  · intro i hsi
    have hd : d i = s i := if_pos hsi
    refine Eq.trans ?_ ((hi (.inl false,i)).trans ((square_integral (hp i)).trans (by rw [hd])))
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : x j = 0
    · simp [hj, f, resolventKernel]
    · simp [p, hj, f, hd, resolventKernel, mul_assoc]
  · intro i hsi
    rcases hsi.eq_or_lt with hz | hs
    · simp [← hz, fee]
    have hd : d i = s i := if_pos hs
    refine Eq.trans ?_ ((hi (.inl true,i)).trans ((fee_integral (hp i)).trans (by rw [hd])))
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : x j = 0
    · simp [hj, f, resolventKernel]
    · simp [p, hj, f, hd, resolventKernel, mul_assoc]

  · intro k i hsi
    rcases hsi.eq_or_lt with hz | hs
    · simp [← hz, Penalty.entry]
    have hd : d i = s i := if_pos hs
    refine Eq.trans ?_ ((hi (.inr k,i)).trans (((price k).integral (hp i)).trans (by rw [hd])))
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : x j = 0
    · simp [hj,f]
    · simp [p,hj,f,hd,mul_assoc]

end

/-! The diagonal factors of the
weighted square completion in an eigenbasis of the fresh effect. -/
section
open Connes.Dinur.Bridge Connes.Dinur.BridgeLift Matrix Penalty
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 900000

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Op ι} (hx : 0 ≤ X)
  (c : Penalty) {p : ℝ}

/-- s in the eigenbasis of X. -/
def shrink (p : ℝ) : Op ι := p • res hx p

/-- The PSD diagonal with entries s(a-bs). -/
def weight (p : ℝ) : Op ι :=
  c.a • shrink hx p - c.b • (shrink hx p * shrink hx p)

/-- The multiplier of the test matrix in the dual square. -/
def offset (p : ℝ) : Op ι :=
  act hx fun i => (eig hx i * rat p (eig hx i))/(c.a-c.b*part p (eig hx i))

/-- Spectral price operator at one quadrature node. -/
def nodePrice (p : ℝ) : Op ι := act hx fun i => c.entry p (eig hx i)

/-- Diagonalize the shrinkage operator in the original eigenbasis. -/
lemma shrink_act (p : ℝ) : shrink hx p = act hx fun i => part p (eig hx i) := by
  rw [shrink,res,← map_smul]
  rfl

/-- The shrinkage operator is self-adjoint. -/
lemma shrink_star (p : ℝ) : (shrink hx p)ᴴ = shrink hx p := by
  rw [shrink_act,act_hermitian]

/-- Every shrinkage eigenvalue is between zero and one. -/
lemma part_bounds (hp : p ∈ Set.Ioc (0:ℝ) 1) (i : ι) :
    part p (eig hx i) ∈ Set.Icc (0:ℝ) 1 := by
  have h := eig_nonneg hx i
  have he := add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hp.2) h) hp.1
  exact ⟨mul_nonneg hp.1.le (inv_nonneg.mpr he.le),part_le h ⟨hp.1.le,hp.2⟩ he⟩

/-- Compute the spectral weight used in the square completion. -/
lemma weight_act (p : ℝ) : weight hx c p =
    act hx fun i => part p (eig hx i) * (c.a - c.b * part p (eig hx i)) := by
  rw [weight,shrink_act,← map_mul,← map_smul,← map_smul,← map_sub]
  apply congrArg (act hx)
  funext i
  simp only [Pi.sub_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul]
  ring

/-- The weight in the completed square is self-adjoint. -/
lemma weight_star (p : ℝ) : (weight hx c p)ᴴ = weight hx c p := by
  rw [weight_act,act_hermitian]

/-- The weight in the completed square is positive semidefinite. -/
lemma weight_pos (hp : p ∈ Set.Ioc (0:ℝ) 1) : 0 ≤ weight hx c p := by
  rw [weight_act,← map_zero (act hx)]
  apply act_mono
  intro i
  have e := part_bounds hx hp i
  exact mul_nonneg e.1 (c.positive _ e.2).le

/-- The offset gives exactly the cross term against the shrunken block. -/
lemma offset_cross (hp : p ∈ Set.Ioc (0:ℝ) 1) :
    (offset hx c p)ᴴ * weight hx c p = (block hx p)ᴴ * shrink hx p := by
  rw [offset,act_hermitian,weight_act,block_star,block_act,shrink_act,← map_mul,← map_mul]
  apply congrArg (act hx)
  funext i
  simp only [Pi.mul_apply]
  have hn := (c.positive _ (part_bounds hx hp i).2).ne'
  field_simp

/-- The weighted square of the offset equals the node price. -/
lemma offset_price (hp : p ∈ Set.Ioc (0:ℝ) 1) :
    (offset hx c p)ᴴ * weight hx c p * offset hx c p = nodePrice hx c p := by
  rw [offset_cross hx c hp,block_star,block_act,shrink_act,offset,nodePrice,
    ← map_mul,← map_mul]
  apply congrArg (act hx)
  funext i
  simp only [Pi.mul_apply,entry,value,div_eq_mul_inv]
  ring

end

/-! Dinur/paper/costexpose.tex, eq:expbudget. Operator form of the weighted
Cauchy estimate. The test matrix T is shared by all quadrature nodes. -/
section
open Connes.Dinur.Bridge Connes.Dinur.BridgeLift Matrix
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 900000

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X A : Op ι}

omit [DecidableEq ι] in
/-- Bound the cross term by completing the weighted square. -/
private lemma completion {W : Op ι} (hW : 0 ≤ W) (H U T : Op ι) :
    Tᴴ * (Hᴴ*W*U) + (Hᴴ*W*U)ᴴ * T ≤ Uᴴ*W*U + Tᴴ*(Hᴴ*W*H)*T := by
  have h := (Matrix.nonneg_iff_posSemidef.mp hW).conjTranspose_mul_mul_same (U-H*T)
  rw [← sub_nonneg]
  refine h.nonneg.trans_eq ?_
  simp only [conjTranspose_sub,conjTranspose_mul,conjTranspose_conjTranspose,
    hW.posSemidef.isHermitian.eq,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
  abel

variable (hx : 0 ≤ X) (ha : 0 ≤ A) (c : Penalty) {p : ℝ}

/-- Expand the weighted Gram matrix in the two resolvent terms. -/
private lemma weighted_gram (p : ℝ) (U : Op ι) :
    Uᴴ * weight hx c p * U =
      c.a • (Uᴴ * shrink hx p * U) - c.b • gram (shrink hx p * U) := by
  simp only [weight, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    gram, conjTranspose_mul, shrink_star, Matrix.mul_assoc]

/-- Exact integrand of the matrix entropy remainder, including the derivative term. -/
def charge (p : ℝ) :=
  chargeAt hx p - chargeAt ha p - linearAt ha p (X-A)

/-- Control the full Gram difference at a single resolvent node. -/
lemma full_node (hp : p ∈ Set.Ioc (0:ℝ) 1) :
    gram (block hx p - block ha p) ≤ charge hx ha p := node_bound hx ha hp

/-- Weighted two-cost inequality at one node, before choosing the dual variable. -/
theorem dual_node (hp : p ∈ Set.Ioc (0:ℝ) 1) (T : Op ι) :
    let D := block hx p - block ha p
    let B := (block hx p)ᴴ * D
    c.b • gram D + (Tᴴ * B + Bᴴ * T) ≤
      c.a • charge hx ha p + Tᴴ * nodePrice hx c p * T := by
  let U := (X-A)*res ha p
  have h := completion (weight_pos hx c hp) (offset hx c p) U T
  have he : block hx p - block ha p = shrink hx p * U := by
    rw [block_difference hx ha hp,Matrix.mul_assoc]
    rfl
  have hf : Uᴴ * shrink hx p * U = charge hx ha p := (remainder hx ha hp).symm
  rw [offset_price hx c hp,offset_cross hx c hp,Matrix.mul_assoc (block hx p)ᴴ,
    weighted_gram,hf,← he] at h
  dsimp only
  exact (add_le_add_right h (c.b • gram (block hx p - block ha p))).trans_eq (by abel)

end

/-! Average the dual inequality
in the exact finite factor, keeping an operator-valued cost per branch. -/
open Connes.Dinur.Bridge Connes.Dinur.BridgeLift Matrix Finset
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

omit [DecidableEq ι] in
/-- The product of two weighted stacks is the weighted sum of block products. -/
lemma stack_cross (w : Fin n → ℝ) (hw : ∀ j, 0 ≤ w j) (B C : Fin n → Op ι) :
    (stack w B)ᴴ * stack w C = ∑ j, w j • ((B j)ᴴ * C j) := by
  calc
    _ = ∑ j, (Real.sqrt (w j) • B j)ᴴ * (Real.sqrt (w j) • C j) := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, stack, Matrix.of_apply,
        Matrix.sum_apply, Fintype.sum_prod_type]
    _ = _ := by
      refine sum_congr rfl fun j _ => ?_
      rw [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, Real.mul_self_sqrt (hw j)]

variable {K J : Type} {D : K → Op ι} {pos : ∀ t, 0 ≤ D t} {cost : J → Penalty}
  (Q : ImageRule (spectra D pos) cost) (u v : K)

/-- Branch entropy remainder before taking the conditional mean. -/
def bill := ∑ j, Q.w j • charge (pos u) (pos v) (Q.p j)

/-- Exact quadrature evaluates the sum of node prices as a scalar fee times the effect. -/
lemma price_sum (k : J) :
    (∑ j, Q.w j • nodePrice (pos u) (cost k) (Q.p j)) = (cost k).fee • D u := by
  simp_rw [nodePrice,← map_smul]
  rw [← map_sum]
  conv_rhs => rw [← act_eig (pos u), ← map_smul]
  apply congrArg (act (pos u))
  funext i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact (Q.image k (u,i) (eig_nonneg (pos u) i)).trans (mul_comm ..)

/-- Sum the unprojected Gram estimate over the common quadrature. -/
lemma full_cost :
    gram (matrixAt Q.toRule u - matrixAt Q.toRule v) ≤ bill Q u v := by
  rw [matrixAt,matrixAt,stack_sub,gram_stack _ Q.weight]
  exact sum_le_sum fun j _ => smul_le_smul_of_nonneg_left
    (full_node (pos u) (pos v) (Q.node j)) (Q.weight j)

/-- The integrated charge is positive semidefinite. -/
lemma bill_nn : 0 ≤ bill Q u v :=
  (Matrix.posSemidef_conjTranspose_mul_self _).nonneg.trans (full_cost Q u v)

/-- The dual variable tests the off-diagonal Gram block of the same two factors. -/
theorem integrated_dual (k : J) (T : Op ι) :
    let F := matrixAt Q.toRule u
    let H := F - matrixAt Q.toRule v
    (cost k).b • gram H + (Tᴴ * (Fᴴ * H) + (Fᴴ * H)ᴴ * T) ≤
      (cost k).a • bill Q u v + (cost k).fee • (Tᴴ * D u * T) := by
  have h := sum_le_sum (s := univ) fun j _ => smul_le_smul_of_nonneg_left
    (dual_node (pos u) (pos v) (cost k) (Q.node j) T) (Q.weight j)
  simp only [smul_add, sum_add_distrib, smul_comm (Q.w _) (cost k).b,
    smul_comm (Q.w _) (cost k).a, ← Finset.smul_sum] at h
  have hp : (∑ j, Q.w j • (Tᴴ * nodePrice (pos u) (cost k) (Q.p j) * T)) =
      (cost k).fee • (Tᴴ * D u * T) := by
    calc
      _ = Tᴴ * (∑ j, Q.w j • nodePrice (pos u) (cost k) (Q.p j)) * T := by
        simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
      _ = _ := by rw [price_sum, Matrix.mul_smul, Matrix.smul_mul]
  rw [hp] at h
  dsimp only
  rw [matrixAt,matrixAt,stack_sub,gram_stack _ Q.weight,stack_cross _ Q.weight]
  simp only [bill,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,star_trivial,
    Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
  exact h

end MIPStar.GapFormal.Image
