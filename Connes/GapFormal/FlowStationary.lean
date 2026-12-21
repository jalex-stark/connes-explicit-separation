import Connes.GapFormal.StaticResult

/-! costflow.tex eq:rightenergy and costblock.tex eq:common.
The auxiliary action is a sub-POVM at each point, shared across
directions. The optimal action can omit its nullspace. -/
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

section

/-- Auxiliary point operators shared across all directions. -/
abbrev Action (F ι : Type) := Point F → F → Op ι

/-- Closed constraint on the actions on the right. -/
structure Valid (V : Action F ι) : Prop where
  pos : ∀ x a, 0 ≤ V x a
  cap : ∀ x, ∑ a, V x a ≤ 1

variable {V : Action F ι}

/-- The zero action is feasible. -/
lemma zero_valid : Valid (0 : Action F ι) where
  pos _ _ := le_rfl
  cap _ := by simp

omit [Fintype ι] in
/-- Each feasible auxiliary effect is Hermitian. -/
lemma Valid.herm (v : Valid V) (x : Point F) (a : F) :
    (V x a)ᴴ = V x a := (v.pos x a).posSemidef.isHermitian.eq

omit [Fintype ι] in
/-- Each auxiliary effect is at most the identity. -/
lemma Valid.le (v : Valid V) (x : Point F) (a : F) : V x a ≤ 1 :=
  (single_le_sum (f := V x) (fun i _ => v.pos x i) (mem_univ a)).trans (v.cap x)

/-- The sum of auxiliary squares is at most the identity. -/
lemma Valid.square (v : Valid V) (x : Point F) : ∑ a, V x a * V x a ≤ 1 := by
  refine le_trans (sum_le_sum fun a _ => ?_) (v.cap x)
  rw [← pow_two]
  exact sq_contr (v.pos x a) (v.le x a)

/-- The feasible common actions form a compact set. -/
theorem compact_actions :
    IsCompact {V : Action F ι | Valid V} := by
  letI : CStarAlgebra (Op ι) := {}
  let C := Metric.closedBall (0 : Op ι) ‖(1:Op ι)‖
  have c : IsCompact C := isCompact_closedBall _ _
  apply (isCompact_univ_pi (fun _ : Point F =>
    isCompact_univ_pi (fun _ : F => c))).of_isClosed_subset
  · have e : {V : Action F ι | Valid V} =
        {V | ∀ x a, 0 ≤ V x a} ∩ {V | ∀ x, ∑ a, V x a ≤ 1} := by
      ext V
      exact ⟨fun g => ⟨g.pos,g.cap⟩,fun g => ⟨g.1,g.2⟩⟩
    rw [e]
    simp only [Set.setOf_forall]
    exact IsClosed.inter (isClosed_iInter fun x => isClosed_iInter fun a =>
      isClosed_le continuous_const (by fun_prop))
      (isClosed_iInter fun x => isClosed_le (by fun_prop) continuous_const)
  · intro V h x _ a _
    rw [show C = _ from rfl,Metric.mem_closedBall,dist_zero_right]
    exact CStarAlgebra.norm_le_norm_of_nonneg_of_le (h.pos x a) (h.le x a)

end

/-! costflow.tex eq:variational. A compact positive trace ball with
zero allowed, including in dimension zero. -/
section
open BridgeLift Unitary

variable {H : Op ι} (a : 0 ≤ H)

/-- The trace of a spectral multiplier is the sum of its coefficients. -/
lemma tr_act (f : ι → ℝ) : tr (act a f) = ∑ i, f i := by
  change tr (conjStarAlgAut ℂ _ a.posSemidef.isHermitian.eigenvectorUnitary
    (diagonal (Complex.ofReal ∘ f))) = _
  rw [conjStarAlgAut_apply,cycle,Unitary.coe_star_mul_self,Matrix.one_mul]
  simp [tr]

include a in
/-- The trace of a positive matrix is the sum of its eigenvalues. -/
lemma tr_eig : tr H = ∑ i, eig a i := by
  simpa only [act_eig] using tr_act a (eig a)

include a in
/-- A positive matrix is bounded by its trace times the identity. -/
lemma le_mass : H ≤ tr H • (1 : Op ι) := by
  have e : eig a ≤ tr H • (1 : ι → ℝ) := by
    intro i
    rw [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,tr_eig a]
    exact single_le_sum (f := eig a) (fun j _ => eig_nonneg a j) (mem_univ i)
  simpa only [act_eig,map_smul,map_one] using act_mono a e

include a in
/-- A positive matrix of zero trace vanishes. -/
lemma zero_mass (h : tr H = 0) : H = 0 :=
  le_antisymm (by simpa only [h,zero_smul] using le_mass a) a

omit [DecidableEq ι] in
/-- The real trace is continuous. -/
lemma cont_trace : Continuous (tr (ι := ι)) := (Ramp.traceC (ι := ι)).continuous

/-- Positive matrices with a fixed trace upper bound form a compact set. -/
lemma compact_mass (r : ℝ) :
    IsCompact {X : Op ι | 0 ≤ X ∧ tr X ≤ r} := by
  letI : CStarAlgebra (Op ι) := {}
  have c := isCompact_closedBall (0 : Op ι) ‖r • (1 : Op ι)‖
  apply c.of_isClosed_subset
  · exact IsClosed.inter (isClosed_le continuous_const continuous_id)
      (isClosed_le cont_trace continuous_const)
  · intro X h
    rw [Metric.mem_closedBall,dist_zero_right]
    exact CStarAlgebra.norm_le_norm_of_nonneg_of_le h.1
      ((le_mass h.1).trans (smul_le_smul_of_nonneg_right h.2 zero_le_one))

end

/-! costflow.tex and costblock.tex, eq:common. Expectation of the sum over scalar labels. All
algebra is in the physical projectors. -/
section
variable [Nonempty F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

section

/-- Data indexed by point, private line and scalar letter. -/
abbrev Table (F R : Type) := Point F → Line F → F → R

/-- Average an operator sum over the sampled point and line. -/
def agg (Z : Table F (Op ι)) :=
  mix (Pts).w fun x => mix (S.lines x).w fun l => ∑ i, Z x l i

/-- Average a real sum over the sampled point and line. -/
def sumE (f : Table F ℝ) :=
  (Pts).E fun x => (S.lines x).E fun l => ∑ i, f x l i

/-- Physical projector at a point, line and letter. -/
def letter (x : Point F) (l : Line F) (i : F) := (S.P x l).E i

variable (Z Y : Table F (Op ι)) (f g : Table F ℝ)

/-- Operator averaging preserves sums of tables. -/
lemma agg_add : agg S (Z+Y) = agg S Z + agg S Y := by
  simp only [agg,Pi.add_apply,sum_add_distrib,m_add]

/-- Operator averaging preserves differences of tables. -/
lemma agg_sub : agg S (Z-Y) = agg S Z - agg S Y := by
  simp only [agg,Pi.sub_apply,sum_sub_distrib,m_sub]

/-- Operator averaging commutes with real scaling. -/
lemma agg_scale (r : ℝ) : agg S (r • Z) = r • agg S Z := by
  simp only [agg,Pi.smul_apply,← Finset.smul_sum,m_scale]

/-- Take the adjoint inside the average of operator sums. -/
lemma agg_star : (agg S Z)ᴴ = agg S (fun x l i => (Z x l i)ᴴ) := by
  simp only [agg,mix,conjTranspose_sum,conjTranspose_smul,star_trivial]

/-- Averaging positive entries gives a positive operator. -/
lemma agg_pos {Z : Table F (Op ι)} (h : ∀ x l i, 0 ≤ Z x l i) : 0 ≤ agg S Z :=
  mix_nn (Pts).pos _ fun x => mix_nn (S.lines x).pos _ fun l => sum_nonneg fun i _ => h x l i

/-- Move left multiplication through the operator average. -/
lemma agg_l (X : Op ι) :
    X * agg S Z = agg S (fun x l i => X * Z x l i) := by
  simp only [agg,← m_left,Matrix.mul_sum]

/-- Move right multiplication through the operator average. -/
lemma agg_r (X : Op ι) :
    agg S Z * X = agg S (fun x l i => Z x l i * X) := by
  simp only [agg,← m_right,Matrix.sum_mul]

/-- Take the trace term by term in the operator average. -/
lemma tr_agg : tr (agg S Z) = sumE S fun x l i => tr (Z x l i) := by
  simp only [agg,sumE,mixed_trace,tr_sum]

/-- The averaged sum of nonnegative numbers is nonnegative. -/
lemma sum_pos {f : Table F ℝ} (h : ∀ x l i, 0 ≤ f x l i) : 0 ≤ sumE S f :=
  Draw.nn _ fun x => Draw.nn _ fun l => sum_nonneg fun i _ => h x l i

/-- Pointwise comparison bounds the averaged scalar sum. -/
lemma sum_mono {f g : Table F ℝ} (h : ∀ x l i, f x l i ≤ g x l i) :
    sumE S f ≤ sumE S g :=
  Draw.mono _ fun x => Draw.mono _ fun l => sum_le_sum fun i _ => h x l i

/-- Averaging all physical letter projectors gives the identity. -/
lemma agg_letter : agg S (letter S) = 1 := by simp only [agg,letter,Projectors.sum,m_const]

omit [Nonempty F] in
/-- Each physical letter is an orthogonal projection. -/
lemma letter_orth (x : Point F) (l : Line F) (i : F) : Orth (letter S x l i) :=
  orth (S.P x l) i

end

/-! Optimize on a compact set of
positive matrices and common auxiliary actions. -/
section
variable (T X : Op ι) (V : Action F ι)

/-- Label discrepancies, before averaging the squared norms. -/
def errorAt (x : Point F) (l : Line F) (i : F) :=
  letter S x l i * X - X * V x i

/-- The common-action cost at a specified feasible choice. -/
def effort := sumE S (fun x l i => sqF (errorAt S X V x l i))/2

/-- Trace reward minus the common action penalty. -/
def payoff := tr ((1-T)*(X*Xᴴ)) - lam*effort S X V

/-- The mean squared discrepancy cost is nonnegative. -/
lemma effort_nn : 0 ≤ effort S X V :=
  div_nonneg (sum_pos S fun _ _ _ => sqF_nn _) (by norm_num)

/-- The zero input has zero payoff. -/
lemma zero_payoff : payoff S T 0 V = 0 := by
  simp [payoff,effort,sumE,errorAt,sqF,dot,tr,Draw.const]

/-- Effort is quadratic under real scaling. -/
lemma effort_scale (r : ℝ) : effort S (r • X) V = r^2*effort S X V := by
  simp only [effort,errorAt,Matrix.mul_smul,Matrix.smul_mul,← smul_sub,Block.sq_scale,
    sumE,← Finset.mul_sum,Draw.scale]
  ring

/-- Payoff is quadratic under real scaling. -/
lemma payoff_scale (r : ℝ) : payoff S T (r • X) V = r^2*payoff S T X V := by
  rw [payoff,payoff,effort_scale,conjTranspose_smul,star_trivial,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul,tr_smul,tr_smul]
  ring

/-- Effort varies continuously in the input and auxiliary action. -/
lemma cont_effort :
    Continuous (fun z : Op ι × Action F ι => effort S z.1 z.2) := by
  unfold effort sumE Draw.E sqF dot errorAt
  apply Continuous.div_const
  apply continuous_finset_sum
  intro x _
  apply Continuous.mul continuous_const
  apply continuous_finset_sum
  intro l _
  apply Continuous.mul continuous_const
  apply continuous_finset_sum
  intro i _
  apply cont_trace.comp
  fun_prop

/-- Joint continuity of the payoff. -/
lemma cont_payoff :
    Continuous (fun z : Op ι × Action F ι => payoff S T z.1 z.2) := by
  apply Continuous.sub _ (continuous_const.mul (cont_effort S))
  apply cont_trace.comp
  fun_prop

/-- A joint maximum with the trace bounded above by one. -/
structure Choice (B : Op ι) (V : Action F ι) : Prop where
  pos : 0 ≤ B
  mass : tr B ≤ 1
  valid : Valid V
  best : ∀ Y : Op ι, 0 ≤ Y → tr Y ≤ 1 → ∀ W, Valid W →
    payoff S T Y W ≤ payoff S T B V

/-- Select a maximizing positive matrix and auxiliary action on the compact domain. -/
theorem choose : ∃ B V, Choice S T B V := by
  have c := (compact_mass (ι := ι) 1).prod (compact_actions (F := F) (ι := ι))
  have n : {Y : Op ι | 0 ≤ Y ∧ tr Y ≤ 1}.Nonempty := ⟨0,le_rfl,by simp [tr]⟩
  obtain ⟨⟨B,W⟩,g,m⟩ := c.exists_isMaxOn
    (n.prod (show {Y : Action F ι | Valid Y}.Nonempty from ⟨0,zero_valid⟩))
    (cont_payoff S T).continuousOn
  exact ⟨B,W,g.1.1,g.1.2,g.2,fun Y p q U v => m (a := (Y,U)) ⟨⟨p,q⟩,v⟩⟩

end

/-! Homogeneous form of the positive tests in costflow.tex eq:variational. -/

/-- The penalty multiplier is positive. -/
lemma lam_pos : 0 < lam := by norm_num [lam]

namespace Choice
variable {S} {T B : Op ι} {V : Action F ι} (k : Choice S T B V)
include k

/-- The maximizing input is Hermitian. -/
lemma star : Bᴴ = B := k.pos.posSemidef.isHermitian.eq

/-- The maximum payoff is nonnegative. -/
lemma nonneg : 0 ≤ payoff S T B V := by
  have m := k.best 0 le_rfl (by simp [tr]) _ zero_valid
  rwa [zero_payoff] at m

/-- Compare any positive test with the optimum using squared trace scaling. -/
theorem test {Y : Op ι} (p : 0 ≤ Y) {W : Action F ι} (w : Valid W) :
    payoff S T Y W ≤ payoff S T B V * (tr Y)^2 := by
  rcases (positive p).eq_or_lt with a|a
  · rw [zero_mass p a.symm,zero_payoff]
    exact mul_nonneg k.nonneg (sq_nonneg _)
  have m := k.best ((tr Y)⁻¹ • Y) (smul_nonneg (by positivity) p)
    (by rw [tr_smul,inv_mul_cancel₀ a.ne']) W w
  rwa [payoff_scale,inv_pow,inv_mul_le_iff₀ (by positivity : 0 < tr Y ^ 2),mul_comm (tr Y ^ 2)] at m

/-- A positive maximum requires unit trace at the maximizing input. -/
lemma normalized (g : 0 < payoff S T B V) : tr B = 1 := by
  have e : 1 ≤ tr B ^ 2 := le_of_mul_le_mul_left
    (by simpa only [mul_one] using k.test k.pos k.valid) g
  exact k.mass.antisymm (by nlinarith [positive k.pos])

end Choice

end

/-! Polar reduction for arbitrary left perturbations. -/
section
variable {Y : Op ι} (p : Polar Y)

/-- The polar factor is also contractive on the other side. -/
lemma co_contract : p.V*p.Vᴴ ≤ 1 := by
  have h := add_nonneg (gram_nn (1-p.V*p.Vᴴ))
    ((sub_nonneg.mpr p.contract).posSemidef.mul_mul_conjTranspose_same p.V).nonneg
  rw [conjTranspose_sub,conjTranspose_one,conjTranspose_mul,conjTranspose_conjTranspose] at h
  apply sub_nonneg.mp
  convert h using 1
  noncomm_ring

/-- Recover the positive factor from the original matrix and the polar factor. -/
lemma recover : Yᴴ*p.V = p.X := by
  apply sub_eq_zero.mp
  apply Optimize.frobenius_zero
  have e : dot (Yᴴ*p.V) p.X = sqF Y := by
    rw [dot,conjTranspose_mul,conjTranspose_conjTranspose,rotate,← Matrix.mul_assoc,
      p.starred]
    rfl
  have g := HS.right (co_contract p) Yᴴ
  rw [adj] at g
  refine le_antisymm ?_ (sqF_nn _)
  rw [diff,e,p.square]
  linarith only [g,sqF_nn (Yᴴ*p.V-p.X)]

/-- Compress the entire common action by the polar factor. -/
def compressAll (V : Action F ι) : Action F ι := fun x i => p.compress (V x i)

/-- Polar compression preserves feasibility of the common action. -/
lemma compress_valid {V : Action F ι} (h : Valid V) : Valid (compressAll p V) where
  pos x i := p.compress_nn (h.pos x i)
  cap x := by
    simpa only [compressAll,Polar.compress,Matrix.mul_sum,Matrix.sum_mul]
      using p.compress_le (h.cap x)

end

/-! Arbitrary left tests at a joint maximum in costflow.tex (sec:flow). -/
variable [Nonempty F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

section
variable {Y : Op ι} (p : Polar Y) (V : Action F ι)

/-- Polar reduction does not increase the discrepancy cost. -/
lemma compress_effort : effort S p.X (compressAll p V) ≤ effort S Yᴴ V := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply sum_mono
  intro x l i
  refine le_trans (le_of_eq ?_) (HS.right (co_contract p) (errorAt S Yᴴ V x l i))
  rw [errorAt,errorAt,compressAll,p.press,Matrix.sub_mul,Matrix.mul_assoc _ Yᴴ,recover]

/-- Reducing to the positive polar factor does not lower the payoff. -/
lemma compress_payoff (T : Op ι) :
    payoff S T Yᴴ V ≤ payoff S T p.X (compressAll p V) := by
  rw [payoff,payoff,p.star,p.gram,conjTranspose_conjTranspose]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (compress_effort S p V) lam_pos.le) _

variable {S} {B T : Op ι} {W : Action F ι}

/-- Bound the trace of the polar factor under an arbitrary left perturbation. -/
lemma polar_mass (b : 0 ≤ B) (m : tr B ≤ 1) (Z : Op ι) (p : Polar (Z*B)ᴴ) :
    (tr p.X)^2 ≤ tr (Z*B*Zᴴ) := by
  have e := HS.cs ((Z*root b)ᴴ) (root b*p.V)
  have a : dot ((Z*root b)ᴴ) (root b*p.V) = tr p.X := by
    rw [dot,conjTranspose_conjTranspose,← Matrix.mul_assoc,Matrix.mul_assoc Z,root_sq]
    have h := recover p
    rw [conjTranspose_conjTranspose] at h
    rw [h]
  have c : sqF (Z*root b)ᴴ = tr (Z*B*Zᴴ) := by
    rw [sqF,dot,conjTranspose_conjTranspose,conjTranspose_mul,root_star,
      ← Matrix.mul_assoc,Matrix.mul_assoc Z,root_sq]
  have d : sqF (root b*p.V) ≤ 1 := by
    refine (HS.right (co_contract p) _).trans ?_
    rw [sqF,dot,root_star,root_sq]
    exact m
  rw [← a]
  exact e.trans ((mul_le_of_le_one_right (sqF_nn _) d).trans_eq c)

/-- This form includes the normalizing trace loss of a left perturbation. -/
theorem Choice.perturb (k : Choice S T B W) (Z : Op ι) :
    payoff S T (Z*B) W ≤ payoff S T B W * tr (Z*B*Zᴴ) := by
  let p := polar (Z*B)ᴴ
  have d := compress_payoff S p W T
  rw [conjTranspose_conjTranspose] at d
  exact d.trans ((k.test p.pos (compress_valid p k.valid)).trans
    (mul_le_mul_of_nonneg_left (polar_mass k.pos k.mass Z p) k.nonneg))

end

/-! costflow.tex eq:Euler. Quadratic coefficient of a fixed auxiliary action. -/
section
variable (T X : Op ι) (V : Action F ι)

section

/-- Contribution of one letter discrepancy to the gradient. -/
def residue (x : Point F) (l : Line F) (i : F) :=
  letter S x l i * errorAt S X V x l i - errorAt S X V x l i * V x i

/-- Half gradient of the payoff at fixed auxiliary action. -/
def gradient := (1-T)*X - (lam/2) • agg S (residue S X V)

omit [Nonempty F] in
/-- A linear perturbation gives the corresponding linear change in error. -/
lemma error_shift (Z : Op ι) (t : ℝ) (x : Point F) (l : Line F) (i : F) :
    errorAt S (X+t • Z) V x l i =
      errorAt S X V x l i + t • errorAt S Z V x l i := by
  simp only [errorAt,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,smul_sub]
  abel

omit [Nonempty F] in
/-- Move the linearized discrepancy to the gradient in the inner product. -/
lemma error_grad (v : Valid V) (Z : Op ι) (x : Point F) (l : Line F) (i : F) :
    dot (errorAt S Z V x l i) (errorAt S X V x l i) = dot Z (residue S X V x l i) := by
  conv_lhs => arg 1; unfold errorAt
  simp only [residue,dot,conjTranspose_sub,conjTranspose_mul,v.herm,
    (letter_orth S x l i).star,Matrix.sub_mul,Matrix.mul_sub,tr_sub]
  rw [rotate (V x i * Zᴴ),← Matrix.mul_assoc _ (V x i),rotate _ Zᴴ,Matrix.mul_assoc]

omit [DecidableEq ι] in
/-- Expand the squared norm of a perturbed matrix. -/
lemma sq_shift (U W : Op ι) (t : ℝ) :
    sqF (U+t • W) = sqF U + t^2*sqF W + 2*t*dot W U := by
  rw [plus,Block.sq_scale,dot_sym,dot,conjTranspose_smul,star_trivial,Matrix.smul_mul,
    tr_smul,dot]
  ring

/-- Compute the full quadratic expansion of effort. -/
lemma effort_shift (v : Valid V) (Z : Op ι) (t : ℝ) :
    effort S (X+t • Z) V = effort S X V + t^2*effort S Z V +
      t*dot Z (agg S (residue S X V)) := by
  conv_rhs => arg 2; arg 2; rw [dot,agg_l,tr_agg]
  simp only [effort,sumE,error_shift,sq_shift,error_grad S X V v]
  simp only [dot,sum_add_distrib,← Finset.mul_sum,Draw.add,Draw.scale]
  ring

end

/-! The two quadratic forms in the perturbation estimate of costflow.tex (sec:flow). -/

omit [DecidableEq ι] in
/-- Express the reward cross term by a matrix inner product. -/
lemma pair_cross {A : Op ι} (a : Aᴴ = A) (Z : Op ι) :
    tr (A*(Z*Xᴴ)) = dot Z (A*X) := by
  rw [dot_sym,dot,conjTranspose_mul,a,← Matrix.mul_assoc,rotate (A*Z),← Matrix.mul_assoc]

omit [DecidableEq ι] in
/-- Expand the trace reward along a perturbation. -/
lemma left_shift {A : Op ι} (a : Aᴴ = A) (Z : Op ι) (t : ℝ) :
    tr (A*((X+t • Z)*(X+t • Z)ᴴ)) =
      tr (A*(X*Xᴴ)) + 2*t*dot Z (A*X) + t^2*tr (A*(Z*Zᴴ)) := by
  have g : tr (A*(X*Zᴴ)) = dot Z (A*X) := by
    rw [← Matrix.mul_assoc,rotate]; rfl
  simp only [conjTranspose_add,conjTranspose_smul,star_trivial,Matrix.add_mul,
    Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,tr_add,tr_smul,pair_cross X a Z,g]
  ring

/-- Compute the quadratic expansion of the payoff. -/
lemma payoff_shift (v : Valid V) (a : Tᴴ = T) (Z : Op ι) (t : ℝ) :
    payoff S T (X+t • Z) V = payoff S T X V +
      2*t*dot Z (gradient S T X V) + t^2*payoff S T Z V := by
  have h : (1-T)ᴴ = 1-T := by rw [conjTranspose_sub,conjTranspose_one,a]
  simp only [payoff,left_shift X h,effort_shift S X V v,gradient,dot,Matrix.mul_sub,
    Matrix.mul_smul,tr_sub,tr_smul]
  ring

/-- Compute the quadratic expansion of the perturbed normalization. -/
lemma norm_shift (a : Xᴴ = X) (Z : Op ι) (t : ℝ) :
    tr ((1+t • Z)*X*(1+t • Z)ᴴ) =
      tr X + 2*t*dot Z X + t^2*tr (Z*X*Zᴴ) := by
  have h : tr (Z*X) = dot Z X := by rw [dot_sym,dot,a,rotate]
  have e : tr (X*Zᴴ) = dot Z X := rotate _ _
  simp only [conjTranspose_add,conjTranspose_smul,star_trivial,Matrix.add_mul,
    Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,conjTranspose_one,
    Matrix.one_mul,Matrix.mul_one,tr_add,tr_smul,h,e]
  ring

/-- A quadratic inequality valid for both signs forces the linear term to vanish. -/
lemma linear_vanish {a b : ℝ} (h : ∀ t : ℝ, 2*t*a + t^2*b ≤ 0) : a = 0 := by
  have w := h (a/(1+|b|))
  have d : 0 < 1+|b| := by positivity
  field_simp at w
  by_contra f
  have e : 0 < 2*(1+|b|)+b := by linarith [neg_le_abs b,abs_nonneg b]
  linarith only [mul_pos (sq_pos_of_ne_zero f) e,w]

end

/-! costflow.tex eq:Euler prior to taking the Hermitian part. -/
variable {S} {T B : Op ι} {V : Action F ι} (k : Choice S T B V)
local notation "u₀" => (payoff S T B V)
local notation "G₁" => (gradient S T B V)

namespace Choice

include k

/-- Test the first variation at the optimizer against any matrix. -/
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

/-- Deduce the operator stationarity identity by nondegeneracy. -/
theorem stationary (a : 0 ≤ T) (g : 0 < u₀) : G₁*B = u₀ • B := by
  apply sub_eq_zero.mp
  apply Optimize.frobenius_zero
  have z := k.stationary_pair a g (G₁*B-u₀ • B)
  rw [sqF,dot,Matrix.mul_sub,tr_sub]
  exact sub_eq_zero.mpr z

end Choice

end Flow
end Grove
end MIPStar.GapFormal.ScalePrice
