import Connes.GapFormal.MarchEnlarge
import Connes.Dinur.BridgeHybrid.Opposite

/-! costshift.tex. The estimate inside a single mirror outcome (sec:freegame). -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Travel
open Signal (Draw)
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open BridgeWalsh (ip ip_self ip_sum_r ip_smul_r ip_adj ip_adj' sq_scale sq_sub sq_unit)
open BridgeHybrid (group part part_mul)
open Matrix Finset Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
local notation "N₂" => BridgeJoin.sq
local notation "U" => Draw.uniform
open BridgeJoin (sq_nonnegative)
local notation "coarse" => BridgeHybrid.part

section

/-- Combine the wrong-question cost with the two root charges. -/
lemma spend {a b c s t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : b+a ≤ 9*s) (h' : c ≤ 2*t) :
    b+(√a+√c)^2 ≤ (√(9*s)+√(2*t))^2 := by
  have hs : 0 ≤ 9*s := (add_nonneg hb ha).trans h
  have ht := hc.trans h'
  have e := mul_le_mul (sqrt_le_sqrt (show a ≤ 9*s by linarith only [hb,h]))
    (sqrt_le_sqrt h') (sqrt_nonneg _) (sqrt_nonneg _)
  rw [add_sq,add_sq,sq_sqrt ha,sq_sqrt hc,sq_sqrt hs,sq_sqrt ht]
  linarith only [e,h,h']

variable {Q V : Type} [AddCommGroup V] [Fintype V] (K : Scheme Q V)
local notation "Z" => Q × V
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Fintype Q] [DecidableEq Q]
    [DecidableEq V] (J : Projectors (Q × V) ι) (X : Projectors V ι) (v : ι → ℂ)
    (z : Q × V)

/-- Mean sum of signed comparison costs over the questions. -/
def energy := (U V).E fun k => ∑ q, N₂ (cost K J X v q k)

omit [DecidableEq V] in
/-- Signed comparison energy is nonnegative. -/
lemma energy_nn : 0 ≤ energy K J X v :=
  Draw.nn _ (fun _ => sum_nonneg fun _ _ => sq_nonnegative _)

/-- Split one specified entry off a finite sum. -/
lemma separate (f : Q → ℝ) (x : Q) :
    ∑ q, f q = (∑ q, if q = x then 0 else f q) + f x := by
  conv_rhs => rhs; rw [← Fintype.sum_ite_eq' x f]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  split <;> simp

omit [DecidableEq V] in
/-- Separate outside-question mass from the designated signed comparison. -/
lemma energy_le :
    energy K J X v ≤ 4*other (group J Prod.fst) v z.1 +
      (U V).E (fun k => N₂ (cost K J X v z.1 k)) := by
  rw [energy,← Draw.const (U V) (4*_),← Draw.add]
  refine Draw.mono _ fun k => ?_
  rw [separate _ z.1]
  exact add_le_add (outside K J X v z k) le_rfl

/-- Bound local energy by missed reference mass and auxiliary failures. -/
theorem local_bound :
    energy K J X v ≤ (√(9*other J v z)+√(2*aux K J X v z))^2 := by
  have h := average (U V) (fun k u => X.E u *ᵥ cost K J X v z.1 k) (piece K J X v z)
  simp only [total] at h
  refine (energy_le K J X v z).trans ?_
  refine (add_le_add le_rfl (sqrt_le_iff.mp h).2).trans ?_
  exact spend (Draw.nn _ (fun _ => sum_nonneg fun _ _ => sq_nonnegative _))
    (mul_nonneg (by norm_num) (other_nn _ _ _))
    (Draw.nn _ (fun _ => sum_nonneg fun _ _ => sq_nonnegative _))
    (three K J X v z) (enlarge K J X v z)

end

/-! Commuting measurements in the joint player space (sec:freegame). -/
section
variable {A B ι : Type} [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]
    {M : Projectors A ι} {N : Projectors B ι} (v : ι → ℂ)

/-- All pairs of outcomes commute. In the application they act on opposite tensor factors. -/
def Apart (M : Projectors A ι) (N : Projectors B ι) :=
  ∀ a b, Commute (M.E a) (N.E b)

/-- Commutation of two measurement families is symmetric. -/
theorem Apart.symm (h : Apart M N) : Apart N M := fun b a => (h a b).symm

omit [DecidableEq ι] in
/-- Exchange the order of commuting actions on a vector. -/
lemma commute_vec {T W : Op ι} (h : Commute T W) :
    T *ᵥ W *ᵥ v = W *ᵥ T *ᵥ v := by rw [mulVec_mulVec,h.eq,mulVec_mulVec]

variable {S T : Type} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]

/-- Group outcomes of the first commuting measurement. -/
lemma Apart.coarseL (h : Apart M N) (f : A → S) : Apart (group M f) N := by
  intro s b
  change coarse M f s * N.E b = N.E b * coarse M f s
  rw [BridgeHybrid.part,Matrix.sum_mul,Matrix.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  split
  · exact (h a b).eq
  · simp

/-- Group outcomes of the second commuting measurement. -/
lemma Apart.coarseR (h : Apart M N) (g : B → T) : Apart M (group N g) :=
  (h.symm.coarseL g).symm

/-- Preserve commutation when grouping both measurements. -/
lemma Apart.coarsen (h : Apart M N) (f : A → S) (g : B → T) :
    Apart (group M f) (group N g) := (h.coarseL f).coarseR g

/-- A real diagonal multiplier commutes with the opposite outcomes. -/
lemma Apart.mult (h : Apart M N) (f : A → ℝ) (b : B) :
    Commute (diag M f) (N.E b) := by
  change diag M f * N.E b = N.E b * diag M f
  rw [diag,Matrix.sum_mul,Matrix.mul_sum]
  exact sum_congr rfl fun a _ => by rw [Matrix.smul_mul,Matrix.mul_smul,(h a b).eq]

/-- Cost of a binary event on a sequential pair. The later measurement comes first. -/
def risk (M : Projectors A ι) (N : Projectors B ι) (v : ι → ℂ) (f : A → B → Bool) :=
  ∑ b, ∑ a, if f a b then N₂ (M.E a *ᵥ N.E b *ᵥ v) else 0

/-- Comparison risk is nonnegative. -/
lemma risk_nn (M : Projectors A ι) (N : Projectors B ι) (f : A → B → Bool) :
    0 ≤ risk M N v f :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split; exact sq_nonnegative _; exact le_rfl

/-- Exchange commuting measurements and transpose the comparison event. -/
lemma risk_symm (h : Apart M N) (f : A → B → Bool) :
    risk M N v f = risk N M v (fun b a => f a b) := by
  rw [risk,risk,sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [commute_vec v (h a b)]

end

/-! Reading either outcome through a classical function (sec:freegame). -/
open BridgeHybrid (mismatch)

section
variable {A B ι : Type} [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]
    {M : Projectors A ι} {N : Projectors B ι} (v : ι → ℂ)

section
variable {S T : Type} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]

/-- Enlarging a loss event can only increase its risk. -/
lemma risk_mono (M : Projectors A ι) (N : Projectors B ι)
    {f g : A → B → Bool} (h : ∀ a b, f a b → g a b) :
    risk M N v f ≤ risk M N v g := by
  refine sum_le_sum fun b _ => sum_le_sum fun a _ => ?_
  by_cases e : f a b
  · simp [e,h a b e]
  rw [if_neg e]
  split
  · exact sq_nonnegative _
  exact le_rfl

/-- Read the first outcome through a deterministic map. -/
lemma risk_left (M : Projectors A ι) (N : Projectors B ι)
    (f : A → S) (g : S → B → Bool) :
    risk (group M f) N v g = risk M N v (fun a b => g (f a) b) := by
  refine sum_congr rfl fun b _ => ?_
  simp only [group,part_sq,ite_sum_zero]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single (f a)]
  · simp
  · intro i _ h
    simp only [if_neg (Ne.symm h),ite_self]
  simp

/-- Read the second outcome through a deterministic map. -/
lemma risk_right (h : Apart M N) (f : B → S) (g : A → S → Bool) :
    risk M (group N f) v g = risk M N v (fun a b => g a (f b)) := by
  rw [risk_symm _ (h.coarseR f),risk_left,risk_symm _ h.symm]

/-- Pull a comparison of two readouts back to the original outcomes. -/
lemma readout (h : Apart M N) (f : A → S) (g : B → T) (loss : S → T → Bool) :
    risk (group M f) (group N g) v loss = risk M N v (fun a b => loss (f a) (g b)) := by
  rw [risk_left,risk_right _ h]

/-- Sum the missed conditional masses to obtain disagreement. -/
lemma dispute [DecidableEq A] (M N : Projectors A ι) :
    risk M N v mismatch = ∑ a, other M (N.E a *ᵥ v) a := by
  simp only [risk,mismatch,decide_eq_true_eq,ne_eq,ite_not,other]

/-- Disagreement of commuting measurements is symmetric. -/
lemma mis_symm {M N : Projectors S ι} (h : Apart M N) :
    risk M N v mismatch = risk N M v mismatch := by
  rw [risk_symm _ h]
  congr 1
  funext b a
  simp [mismatch,eq_comm]

end

/-! Opposite array norm versus the dispute probability (sec:freegame). -/
section

/-- A pair of commuting projections evaluates their cross term as a squared norm. -/
lemma orthopair (h : Apart M N) (a : A) (b : B) :
    N₂ (M.E a *ᵥ N.E b *ᵥ v) = ip (M.E a *ᵥ v) (N.E b *ᵥ v) := by
  rw [sq_proj,commute_vec v (h a b),ip_adj,proj_star,mulVec_mulVec,N.proj,
    commute_vec v (h a b).symm,ip_adj',proj_star]

variable [DecidableEq A]

/-- The selected mass and missed mass sum to total energy. -/
lemma complementary (M : Projectors A ι) (a : A) :
    other M v a + N₂ (M.E a *ᵥ v) = N₂ v := by
  rw [← total M v,separate (fun b => N₂ (M.E b *ᵥ v)) a]
  rfl

/-- Relate squared distance between opposite projected arrays to mismatch. -/
lemma opposite {P : Projectors A ι} (h : Apart M P) :
    ∑ a, N₂ (M.E a *ᵥ v - P.E a *ᵥ v) = 2*risk M P v mismatch := by
  have d : risk M P v mismatch + ∑ a, ip (M.E a *ᵥ v) (P.E a *ᵥ v) = N₂ v := by
    rw [dispute,← sum_add_distrib]
    simp only [← orthopair v h,complementary,total]
  simp only [sq_sub,sum_sub_distrib,sum_add_distrib,total,← mul_sum]
  linarith only [d]

end

/-! Changing a sequential measurement before projecting a loss event (sec:freegame). -/
section

omit [DecidableEq ι] in
/-- Insert an intermediate vector under a Boolean loss mask. -/
lemma mask_step (f : Bool) (x y : ι → ℂ) :
    (if f then N₂ x else 0) ≤ (√(N₂ (x-y)) + √(if f then N₂ y else 0))^2 := by
  split
  · exact split x y
  exact sq_nonneg _

/-- Sum the masked comparison over the projection outcomes. -/
lemma mask (M : Projectors A ι) (x y : ι → ℂ) (f : A → Bool) :
    (∑ a, if f a then N₂ (M.E a *ᵥ x) else 0) ≤
    (√(N₂ (x-y))+√(∑ a, if f a then N₂ (M.E a *ᵥ y) else 0))^2 := by
  have h := Signal.sum_triangle
    (fun a => sq_nonnegative (M.E a *ᵥ x - M.E a *ᵥ y))
    (fun a => show 0 ≤ if f a then N₂ (M.E a *ᵥ y) else 0 by
      split; exact sq_nonnegative _; exact le_rfl)
    (fun a => mask_step (f a) (M.E a *ᵥ x) (M.E a *ᵥ y))
  simp only [← mulVec_sub,total] at h
  exact (sqrt_le_iff.mp h).2

/-- Transfer one side of the event using the mismatch of the two readings. -/
lemma transfer [DecidableEq B] (M : Projectors A ι) {R : Projectors B ι}
    (h : Apart N R) (f : A → B → Bool) :
    √(risk M N v f) ≤ √(2*risk N R v mismatch) + √(risk M R v f) := by
  rw [← opposite v h,risk,risk]
  exact Signal.sum_triangle
    (fun b => sq_nonnegative (N.E b *ᵥ v - R.E b *ᵥ v))
    (fun _ => sum_nonneg fun _ _ => by split; exact sq_nonnegative _; exact le_rfl)
    (fun b => mask M (N.E b *ᵥ v) (R.E b *ᵥ v) (fun a => f a b))

end

/-! Removing the orthogonal mirror stack (sec:freegame). -/
variable {S T : Type} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]

omit [DecidableEq S] in
/-- Sum out a commuting family of mirror projectors in a comparison. -/
lemma risk_sum {R : Projectors S ι} (h : Apart M R) (g : Apart N R)
    (f : A → B → Bool) : ∑ s, risk M N (R.E s *ᵥ v) f = risk M N v f := by
  simp only [risk]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp only [commute_vec v (g b _),commute_vec (N.E b *ᵥ v) (h a _),
    sum_ite_irrel,total,sum_const_zero]

section
variable {Q V : Type} [AddCommGroup V] [Fintype V] (K : Scheme Q V)
local notation "Z" => Q × V
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Fintype Q] [DecidableEq Q]
    [DecidableEq V] {J M : Projectors (Q × V) ι} {X : Projectors V ι} (v : ι → ℂ)
    (z : Q × V)

/-- Sum auxiliary charges over the mirror outcomes and retain the physical events. -/
lemma aux_drop (h : Apart J M) (g : Apart X M) :
    ∑ z, aux K J X (M.E z *ᵥ v) z ≤
    ∑ i, risk X (group J (K.test i)) v (K.bad i) := by
  unfold aux
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [← risk_sum v g (h.coarseL (K.test i))]
  refine sum_le_sum fun a _ => ?_
  exact single_le_sum (f:=fun t =>
    ∑ u, if K.bad i u t then N₂ (X.E u *ᵥ coarse J (K.test i) t *ᵥ M.E a *ᵥ v)
      else 0)
    (fun _ _ => sum_nonneg fun _ _ => by split; exact sq_nonnegative _; exact le_rfl)
    (mem_univ (K.test i a))

omit [DecidableEq V] in
/-- Resolve the energy over the orthogonal mirror branches. -/
lemma energy_sum (h : Apart J M) (g : Apart X M) :
    ∑ z, energy K J X (M.E z *ᵥ v) = energy K J X v := by
  unfold energy
  rw [← Draw.sum]
  refine Draw.cong _ fun k => ?_
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  have hq (z : Z) : Commute (branch J q) (M.E z) := h.coarseL Prod.fst q z
  have hs (z : Z) : Commute (signed K J q k) (M.E z) := h.mult _ z
  have hw (z : Z) : Commute (walk K X q k) (M.E z) :=
    g.mult (fun u => sign K q u k) z
  simp only [cost,commute_vec v (hq _),commute_vec v (hs _),
    commute_vec (branch J q *ᵥ v) (hw _),← mulVec_sub,total]

end

end

/-! Three opposite reference prompts (sec:freegame). -/
variable {Q V : Type} [AddCommGroup V] [Fintype V] (K : Scheme Q V)
local notation "Z" => Q × V

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Fintype Q] [DecidableEq Q]
    [DecidableEq V] {J M : Projectors (Q × V) ι} {X : Projectors V ι} (v : ι → ℂ)
    (z : Q × V)
variable (R : Fin 3 → Projectors (Q × V) ι)

/-- Compare a restricted joint readout with its reference. -/
def checkJ (i : Fin 3) (a b : Z) := mismatch (K.test i a) (K.ref i b)
/-- Compare one vector block with the corresponding reference block. -/
def checkX (i : Fin 3) (u : V) (b : Z) := mismatch (K.block i u) (K.block i b.2)

/-- Total of the three joint reference errors. -/
def refsJ (J : Projectors (Z) ι) := ∑ i, risk J (R i) v (checkJ K i)
/-- Total of the three block reference errors. -/
def refsX (X : Projectors V ι) := ∑ i, risk X (R i) v (checkX K i)

/-- Use both comparisons to pay for one restricted disagreement. -/
lemma reference (i : Fin 3) (h : Apart J (R i)) (g : Apart X (R i)) :
    √(risk X (group J (K.test i)) v (K.bad i)) ≤
    √(2*risk J (R i) v (checkJ K i)) + √(risk X (R i) v (checkX K i)) := by
  refine (transfer v X (h.coarsen (K.test i) (K.ref i)) (K.bad i)).trans ?_
  rw [readout _ h,risk_right _ g]
  refine add_le_add le_rfl (sqrt_le_sqrt (risk_mono _ _ _ ?_))
  intro u b hb
  simp only [checkX,mismatch,decide_eq_true_eq]
  intro he
  rw [K.agree i b u he] at hb
  contradiction

/-- Sum the reference estimates over the three blocks. -/
lemma references (h : ∀ i, Apart J (R i)) (g : ∀ i, Apart X (R i)) :
    √(∑ i, risk X (group J (K.test i)) v (K.bad i)) ≤
    √(2*refsJ K v R J) + √(refsX K v R X) := by
  rw [refsJ,mul_sum]
  exact Signal.sum_triangle
    (fun i => mul_nonneg (by norm_num) (risk_nn v J (R i) (checkJ K i)))
    (fun i => risk_nn v X (R i) (checkX K i))
    (fun i => (sqrt_le_iff.mp (reference K v R i (h i) (g i))).2)

/-! costshift.tex, eq:jointloss in the costpacked.tex, sec:packed three-block case. -/

/-- Combined root price of mirror disagreement and both sets of reference comparisons
(eq:jointloss). -/
def price (K : Scheme Q V) (J : Projectors (Z) ι) (X : Projectors V ι)
    (M : Projectors (Z) ι) (R : Fin 3 → Projectors (Z) ι) (v : ι → ℂ) :=
  3*√(risk J M v mismatch) + 2*√(refsJ K v R J) + √2*√(refsX K v R X)

/-- eq:jointloss. With three blocks the squared mirror price is nine. -/
theorem joint (h : Apart J M) (g : Apart X M)
    (p : ∀ i, Apart J (R i)) (q : ∀ i, Apart X (R i)) :
    √(energy K J X v) ≤ price K J X M R v := by
  have w := Signal.sum_triangle
    (fun a => mul_nonneg (by norm_num : (0 : ℝ) ≤ 9) (other_nn J (M.E a *ᵥ v) a))
    (fun a => mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (aux_nn K J X (M.E a *ᵥ v) a))
    (fun a => local_bound K J X (M.E a *ᵥ v) a)
  rw [energy_sum _ _ h g,← mul_sum,← mul_sum,← dispute,
    sqrt_mul (by norm_num : (0 : ℝ) ≤ 9),sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    show √(9:ℝ) = 3 by norm_num] at w
  have e := (sqrt_le_sqrt (aux_drop K v h g)).trans (references K v R p q)
  rw [sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at e
  refine w.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left e (sqrt_nonneg _))).trans ?_)
  rw [mul_add,← mul_assoc,mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  unfold price
  exact le_of_eq (by ring)

end MIPStar.GapFormal.ScalePrice.Travel
