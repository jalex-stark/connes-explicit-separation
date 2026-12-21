import Connes.GapFormal.ScaleFromCubic

/-! Dinur/paper/costpower.tex, eq:quadratic. One side after fixing
the inspected hyperplane. We only use pairwise independence outside it. -/
noncomputable section
namespace MIPStar.GapFormal.Power
open Signal ScalePrice.Channel Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

section
variable {O I X ι : Type} [Fintype I] [Fintype X] [Nonempty X] [DecidableEq X]
  [Fintype ι] [DecidableEq ι] {p : Draw I} {z : O → I → X}
local notation "UX" => Draw.uniform X

/-- The one- and two-coordinate marginal laws on a fiber. -/
structure Letters (p : Draw I) (z : O → I → X) : Prop where
  one : ∀ a f, p.E (fun i => f (z a i)) = (UX).E f
  two : ∀ a b, a ≠ b → ∀ f : X → X → ℝ,
    p.E (fun i => f (z a i) (z b i)) = (UX).E fun x => (UX).E (f x)

namespace Letters
variable (h : Letters p z)
include h

omit [DecidableEq X] in
/-- Each fresh position has the uniform law needed for conditioning. -/
lemma law (a : O) : Lawful p (z a) (fun _ => ()) (Draw.point ()) := by
  intro f
  simp only [Draw.point_E]
  exact h.one a (fun x => f x ())

/-- Conditional law of the whole address given one outside letter. -/
def given (a : O) (x : X) : Draw I :=
  givenAt p (z a) _ _ (h.law a) x

/-- Recover a scalar expectation by averaging conditional draws. -/
lemma recover (a : O) (f : X → I → ℝ) :
    (UX).E (fun x => (h.given a x).E (f x)) = p.E (fun i => f (z a i) i) :=
  reconstruct _ _ _ _ (h.law a) _

omit [Fintype ι] [DecidableEq ι] in
/-- Recover a matrix expectation by averaging conditional draws. -/
lemma cond (a : O) (T : X → I → Op ι) :
    mix (UX).w (fun x => mix (h.given a x).w (T x)) =
      mix p.w (fun i => T (z a i) i) :=
  m_cond _ _ _ _ (h.law a) _

omit [DecidableEq X] [Fintype ι] [DecidableEq ι] in
/-- Average a function of one fresh letter under its uniform law. -/
lemma letter (a : O) (T : X → Op ι) :
    mix p.w (fun i => T (z a i)) = mix (UX).w T := by
  ext i j; apply Complex.ext
  · simp only [m_re]; exact h.one a (fun x => (T x i j).re)
  · simp only [m_im]; exact h.one a (fun x => (T x i j).im)

omit [DecidableEq X] [DecidableEq ι] in
/-- At distinct fresh positions pairwise independence factors the matrix product mean. -/
lemma pairMix {a b : O} (ne : a ≠ b) (U V : X → Op ι) :
    mix p.w (fun i => U (z a i)*V (z b i)) = mix (UX).w U * mix (UX).w V := by
  rw [← m_right]
  simp_rw [← m_left]
  ext i j; apply Complex.ext
  · simp only [m_re]; exact h.two _ _ ne (fun x y => ((U x * V y) i j).re)
  · simp only [m_im]; exact h.two _ _ ne (fun x y => ((U x * V y) i j).im)

end Letters

end

/-! costpower.tex, eq:quadratic. Matrix-valued conditional projections. -/
section
variable {O I X ι : Type} [Fintype O] [Fintype I] [Fintype X] [Nonempty X] [DecidableEq X]
  [Fintype ι] [DecidableEq ι] {p : Draw I} {z : O → I → X}
local notation "UX" => Draw.uniform X

namespace Letters

variable (h : Letters p z) (S : I → Op ι)

section

/-- Project onto the functions of the letter at a. -/
def seen (a : O) (x : X) := mix (h.given a x).w S

/-- Sum of the projections. -/
def total (i : I) := ∑ a, h.seen S a (z a i)

/-- Sum of their second moments. -/
def bill := ∑ a, mix (UX).w fun x => h.seen S a x * h.seen S a x

omit [Fintype ι] [DecidableEq ι] [Fintype O] in
/-- Averaging a conditional projection recovers the original mean. -/
lemma seen_mean (a : O) : mix (UX).w (h.seen S a) = mix p.w S :=
  h.cond a (fun _ => S)

omit [DecidableEq ι] in
/-- Compute the cross moment with the projection sum on the left. -/
lemma left : mix p.w (fun i => h.total S i*S i) = h.bill S := by
  simp only [total,Finset.sum_mul,m_sum,bill]
  refine sum_congr rfl fun a _ => ?_
  rw [← h.cond a (fun x i => h.seen S a x*S i)]
  simp only [m_left,seen]

omit [DecidableEq ι] in
/-- Compute the cross moment with the projection sum on the right. -/
lemma right : mix p.w (fun i => S i*h.total S i) = h.bill S := by
  simp only [total,Finset.mul_sum,m_sum,bill]
  refine sum_congr rfl fun a _ => ?_
  rw [← h.cond a (fun x i => S i*h.seen S a x)]
  simp only [m_right,seen]

omit [DecidableEq ι] in
/-- Orthogonality gives the second moment of the centered projection sum. -/
theorem diag (e : mix p.w S = 0) :
    mix p.w (fun i => h.total S i*h.total S i) = h.bill S := by
  simp only [total,Finset.sum_mul,Finset.mul_sum,m_sum,bill]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single a]
  · exact h.letter a (fun x => h.seen S a x * h.seen S a x)
  · intro b _ ne
    rw [h.pairMix ne (h.seen S b) (h.seen S a),h.seen_mean,e,Matrix.zero_mul]
  · simp

end

/-! costpower.tex eq:quadratic. Bound the squared projections before lifting. -/

/-- Bound the sum of conditional squares by the original second moment (eq:quadratic). -/
theorem bessel (e : mix p.w S = 0) (s : ∀ i, (S i)ᴴ = S i) :
    h.bill S ≤ mix p.w (fun i => S i*S i) := by
  have t (i) : (h.total S i)ᴴ = h.total S i := by
    unfold total seen
    rw [conjTranspose_sum]
    exact sum_congr rfl fun _ _ => m_herm _ _ s
  have a (i) : 0 ≤ (S i-h.total S i)*(S i-h.total S i) := by
    simpa only [conjTranspose_sub,s,t] using
      (posSemidef_conjTranspose_mul_self (S i-h.total S i)).nonneg
  have b := mix_nn p.pos _ a
  simp only [sub_mul,mul_sub,m_sub,h.diag S e,h.left,h.right,sub_self,sub_zero] at b
  exact sub_nonneg.mp b

/-- The first line of the Bessel bound of sec:qpower. -/
theorem centered (s : ∀ i, 0 ≤ S i) (u : ∀ i, S i ≤ 1) :
    (∑ a, mix (UX).w fun x =>
      (h.seen S a x - mix p.w S) * (h.seen S a x - mix p.w S)) ≤
      mix p.w S - mix p.w S * mix p.w S := by
  let M := mix p.w S
  let T := fun i => S i - M
  have zt : mix p.w T = 0 := by rw [m_sub,m_const,sub_self]
  have st (i) : (T i)ᴴ = T i := by
    rw [conjTranspose_sub,(s i).posSemidef.isHermitian.eq,
      (mix_nn p.pos S s).posSemidef.isHermitian.eq]
  have seenT a x : h.seen T a x = h.seen S a x - M := by
    simp only [seen,T,m_sub,m_const]
  have b := h.bessel T zt st
  simp only [bill,seenT] at b
  refine b.trans ?_
  simp only [T,sub_mul,mul_sub,m_sub,m_right,m_left,m_const,M,sub_self,sub_zero]
  exact sub_le_sub (m_mono p fun i => BridgeFiber.effect_sq_le (s i) (u i)) le_rfl

/-! One common dilation for all outside positions. -/
variable {A : Type} [Fintype A] (e : O → I → A → Op ι)

/-- Conditional projective measurements, with all their changes charged once. -/
structure Lifted where
  n : ℕ
  W : Matrix (Fin n) ι ℂ
  V : O → X → Matrix (Fin n) ι ℂ
  P : O → X → Projectors A (Fin n)
  mean : ∀ a, mix (UX).w (fun x => gram (V a x)) = mix p.w S
  ref : ∀ a x b, (V a x)ᴴ * (P a x).E b * V a x =
    mix (h.given a x).w (fun i => e a i b)
  change : (∑ a, mix (UX).w (fun x => gram (V a x - W))) ≤ 1 - mix p.w S

/-- Dilate all outside positions using one common auxiliary space. -/
theorem lift [Nonempty A] (s : ∀ i, 0 ≤ S i) (u : ∀ i, S i ≤ 1)
    (ep : ∀ a i b, 0 ≤ e a i b) (et : ∀ a i, ∑ b, e a i b = S i) :
    Nonempty (Lifted h S e) := by
  let D : Option (O × X) → Op ι
    | none => mix p.w S
    | some (a,x) => h.seen S a x
  have d : ∀ t, 0 ≤ D t := by
    rintro (_|⟨a,x⟩)
    · exact mix_nn p.pos _ s
    · exact mix_nn (h.given a x).pos _ s
  obtain ⟨F⟩ := BridgeLift.factor_nonneg D d
  obtain ⟨L⟩ := BridgePVM.dilation A ι (Fin F.n × ι)
  have r (a) (x) := L.refine (F.V (some (a,x)))
    (fun b => mix (h.given a x).w (fun i => e a i b))
    (fun b => mix_nn (h.given a x).pos _ fun i => ep a i b)
    (by rw [mix_sum,F.exact_gram]; simp only [et,D,seen])
  choose P P' using r
  refine ⟨⟨L.n,L.W * F.V none,fun a x => L.W * F.V (some (a,x)),P,?_,P',?_⟩⟩
  · intro a
    simp only [gram_comp L.iso,F.exact_gram,D,h.seen_mean]
  · simp only [← Matrix.mul_sub,gram_comp L.iso]
    have H := F.shift none some (fun t => (UX).w t.2) 1
      (fun t => (UX).pos _) zero_le_one
      (by rw [Fintype.sum_prod_type,one_smul]; exact h.centered S s u)
    rw [Fintype.sum_prod_type,one_smul] at H
    exact H

end Letters
end

/-! Undo the posterior sampling on both sides. -/
section
variable {O I J X Y A B ι κ : Type}
  [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
  [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]
  {p : Draw I} {q : Draw J} {z : O → I → X} {w : O → J → Y}
  {G : Game X Y A B}
local notation "UX" => Draw.uniform X
local notation "UY" => Draw.uniform Y

section

/-- The input letter pair is uniform and independent. -/
def Free (G : Game X Y A B) : Prop := ∀ x y, G.μ x y = (UX).w x * (UY).w y

omit [Fintype A] [Fintype B] in
/-- Expand free-game expectation as two independent uniform averages. -/
lemma Free.avg (g : Free G) (f : X → Y → ℝ) :
    GapFormal.avg G f = (UX).E fun x => (UY).E (f x) := by
  simp only [GapFormal.avg,g _ _,Draw.E,Finset.mul_sum,mul_assoc]

omit [Fintype A] [Fintype B] in
/-- Pairing the two uniform means gives the mean pairing. -/
lemma Free.pairMean (g : Free G) (v : ι × κ → ℂ) (S : X → Op ι) (T : Y → Op κ) :
    GapFormal.avg G (fun x y => pair v (S x) (T y)) = pair v (mix (UX).w S) (mix (UY).w T) := by
  rw [g.avg,pair_mix_l]
  simp only [pair_mix_r,Draw.E]

variable [DecidableEq X] [DecidableEq Y] (h : Letters p z) (k : Letters q w)
  (v : ι × κ → ℂ)

include h k in
omit [Fintype A] [Fintype B] in
/-- Undo the posterior sampling of a fresh coordinate on both sides. -/
lemma restore (g : Free G) (a : O) (f : X → Y → I → J → ℝ) :
    avg G (fun x y => (h.given a x).E fun i => (k.given a y).E (f x y i)) =
      p.E fun i => q.E fun j => f (z a i) (w a j) i j := by
  rw [g.avg]
  simp_rw [(UY).flip (h.given a _) (fun y i => (k.given a y).E (f _ y i))]
  refine (h.recover a (fun x i => (UY).E fun y => (k.given a y).E (f x y i))).trans ?_
  exact p.cong fun i => k.recover a (fun y j => f (z a i) y i j)

/-- Average the failure event over the two measurement families. -/
lemma bad_mix (p : Draw I) (q : Draw J) (E : I → A → Op ι) (F : J → B → Op κ)
    (V : A → B → Bool) :
    (∑ a, ∑ b, if V a b then 0 else
      pair v (mix p.w (fun i => E i a)) (mix q.w (fun j => F j b))) =
      p.E fun i => q.E fun j => ∑ a, ∑ b, if V a b then 0 else pair v (E i a) (F j b) := by
  simp only [Draw.sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  split
  · rw [q.const,p.const]
  · rw [pair_mix_l]
    simp only [Draw.E,pair_mix_r]

end

/-! One fresh comparison for a common summary. -/
variable [Fintype O] [DecidableEq X] [DecidableEq Y] [DecidableEq ι] [DecidableEq κ]
  {h : Letters p z} {k : Letters q w} {S : I → Op ι} {T : J → Op κ}
  {e : O → I → A → Op ι} {f : O → J → B → Op κ}
  (L : Letters.Lifted h S e) (R : Letters.Lifted k T f) (v : ι × κ → ℂ)
  {δ r : ℝ}

/-- Exact bad mass at one outside position, prior to summing over the summaries. -/
def bad (G : Game X Y A B) (p : Draw I) (q : Draw J) (z : O → I → X)
    (w : O → J → Y) (v : ι × κ → ℂ) (e : O → I → A → Op ι) (f : O → J → B → Op κ)
    (a : O) :=
  p.E fun i => q.E fun j => ∑ b, ∑ c, if G.V (z a i) (w a j) b c then 0 else
    pair v (e a i b) (f a j c)

/-- Mean Gram operator of a fresh branch's deviation from the common summary. -/
def diff (a : O) := mix (UX).w fun x => gram (L.V a x - L.W)

/-- The variance transfer from lem:correlated at zero correlation avoids
a triangle inequality between the two changes of local factor. -/
theorem branch (g : Free G) (ht : G.total ≠ 0) (hq : G.qValue ≤ 1-δ)
    (hd : 0 ≤ δ) (hr : 0 < r) (hu : r ≤ 1) (a : O) :
    r*(1-r)*δ * pair v (mix p.w S) (mix q.w T) -
      (1-r)*bad G p q z w v e f a ≤
    r*(pair v (diff L a) (mix q.w T) + pair v (mix p.w S) (diff R a)) := by
  let Z := fun x y => (L.V a x ⊗ₖ R.V a y) *ᵥ v
  let U := fun x => (L.V a x ⊗ₖ R.W) *ᵥ v
  let V := fun y => (L.W ⊗ₖ R.V a y) *ᵥ v
  have H := GapFormal.transfer ht hq hd
    (correlation_product G _ _ (UX).total (UY).total g) le_rfl zero_lt_one hr hu
    (L.P a) (R.P a) Z U V
  have b : avg G (fun x y => event (Z x y) (L.P a x) (R.P a y) (reject G x y)) =
      bad G p q z w v e f a := by
    have inv (b : Bool) (t : ℝ) : (if !b then t else 0) = (if b then 0 else t) := by
      cases b <;> rfl
    simp only [event,Z,reject,pair_factor,L.ref,R.ref,inv,bad_mix]
    exact restore h k g a (fun x y i j => ∑ b, ∑ c, if G.V x y b c then 0 else
      pair v (e a i b) (f a j c))
  rw [b,sub_zero,one_mul] at H
  simp only [Z,U,V,← Matrix.sub_mulVec,← tensor_sub_l,← tensor_sub_r,
    sq_factor,g.pairMean,L.mean,R.mean] at H
  exact H

/-! Sum one branch over every uninspected position. -/

/-- Counting rather than probability measure on positions leaves the two charges independent of
the number of sites (eq:quadratic). -/
theorem positions [Nonempty A] [Nonempty B] (g : Free G) (ht : G.total ≠ 0)
    (hq : G.qValue ≤ 1-δ) (hd : 0 ≤ δ) (hr : 0 < r) (hu : r ≤ 1)
    (h : Letters p z) (k : Letters q w)
    (s : ∀ i, 0 ≤ S i) (t : ∀ j, 0 ≤ T j)
    (s' : ∀ i, S i ≤ 1) (t' : ∀ j, T j ≤ 1)
    (ep : ∀ a i b, 0 ≤ e a i b) (fp : ∀ a j c, 0 ≤ f a j c)
    (et : ∀ a i, ∑ b, e a i b = S i) (ft : ∀ a j, ∑ c, f a j c = T j) :
    Fintype.card O * (r*(1-r)*δ) * pair v (mix p.w S) (mix q.w T) -
      (1-r)*(∑ a, bad G p q z w v e f a) ≤
    r*((pair v 1 (mix q.w T) - pair v (mix p.w S) (mix q.w T)) +
      (pair v (mix p.w S) 1 - pair v (mix p.w S) (mix q.w T))) := by
  obtain ⟨l⟩ := h.lift S e s s' ep et
  obtain ⟨m⟩ := k.lift T f t t' fp ft
  have b := sum_le_sum (s := univ) fun a _ => branch l m v g ht hq hd hr hu a
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_assoc,
    ← Finset.mul_sum,← Finset.mul_sum,sum_add_distrib,← pair_sum_l,← pair_sum_r] at b
  refine b.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hr.le)
  · rw [← pair_sub_l]
    exact pair_le_l v l.change (mix_nn q.pos T t)
  · rw [← pair_sub_r]
    exact pair_le_r v (mix_nn p.pos S s) m.change

end

/-! Sum over the exposed labels of the players. -/
section
variable {O I J X Y A B U V K ι κ : Type}
  [Fintype I] [Fintype J] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Fintype U] [Fintype V] [Fintype K] [DecidableEq K]
  (p : Draw I) (q : Draw J) (v : ι × κ → ℂ) (P : I → POVM U ι) (Q : J → POVM V κ)
  (s : U → K) (t : V → K)

/-- Effect for a common summary at an address. -/
def coarse (k : K) (i : I) := group (P i).E s k

omit [Fintype I] [Fintype K] in
/-- Each exposed tag effect is positive. -/
lemma pos (k : K) (i : I) : 0 ≤ coarse P s k i :=
  group_pos (fun u => ((P i).posSemidef u).nonneg) _ _

omit [Fintype I] in
/-- The tag effects sum to the identity. -/
lemma total (i : I) : ∑ k, coarse P s k i = 1 :=
  (group_sum _ _).trans (P i).sum_eq_one

omit [Fintype I] in
/-- Each tag effect is bounded by the identity. -/
lemma below (k : K) (i : I) : coarse P s k i ≤ 1 :=
  (single_le_sum (f := fun l => coarse P s l i) (fun l _ => pos P s l i)
    (mem_univ k)).trans_eq (total P s i)

/-- The mean tag effects still sum to the identity. -/
lemma mean_total : ∑ k, mix p.w (coarse P s k) = 1 := by
  rw [mix_sum]
  simp only [total,m_const]

/-- Pairing against an independently chosen pair of addresses. -/
def prob (f : I → J → U → V → ℝ) :=
  p.E fun i => q.E fun j => ∑ u, ∑ b, f i j u b * pair v ((P i).E u) ((Q j).E b)

/-- Pair the matching tag means to compute the probability of passing. -/
lemma pass :
    (∑ k, pair v (mix p.w (coarse P s k)) (mix q.w (coarse Q t k))) =
      prob p q v P Q fun _ _ u b => if s u = t b then 1 else 0 := by
  have e (S : I → Op ι) (T : J → Op κ) : pair v (mix p.w S) (mix q.w T) =
      p.E fun i => q.E fun j => pair v (S i) (T j) := by
    rw [pair_mix_l]
    simp only [Draw.E,pair_mix_r]
  simp_rw [e]
  simp only [prob,coarse,ite_mul,one_mul,zero_mul]
  simp only [← Draw.sum,group_match]

variable [Fintype A] [DecidableEq A] (f : O → U → A)

/-- Refine the same summary by the fresh answer. -/
def part (k : K) (a : O) (i : I) (b : A) :=
  group (P i).E (fun u => (s u,f a u)) (k,b)

omit [Fintype I] [Fintype K] in
omit [Fintype A] in
/-- Each refined answer effect is positive. -/
lemma part_pos (k : K) (a : O) (i : I) (b : A) : 0 ≤ part P s f k a i b :=
  group_pos (fun u => ((P i).posSemidef u).nonneg) _ _

omit [Fintype I] [Fintype K] in
/-- Summing the refined answers recovers their tag effect. -/
lemma part_total (k : K) (a : O) (i : I) : (∑ b, part P s f k a i b) = coarse P s k i :=
  group_refine _ _ (f a) _

end

/-! Count every failed outside position on accepted flags. -/
section
variable {O I J X Y A B U V K ι κ : Type}
  [Fintype I] [Fintype J] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Fintype U] [Fintype V] [Fintype K] [DecidableEq K]
  {p : Draw I} {q : Draw J} (v : ι × κ → ℂ) (P : I → POVM U ι) (Q : J → POVM V κ)
  (s : U → K) (t : V → K)
variable [Fintype O] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  (f : O → U → A) (l : O → V → B) {G : Game X Y A B}
  {z : O → I → X} {w : O → J → Y}

/-- Count of failures, used only on the pass event. -/
def failures (G : Game X Y A B) (z : O → I → X) (w : O → J → Y)
    (f : O → U → A) (l : O → V → B) (i : I) (j : J) (u : U) (b : V) :=
  ∑ a, if G.V (z a i) (w a j) (f a u) (l a b) then (0:ℝ) else 1

/-- Sum the conditional failure charges over exposed tags and uninspected positions. -/
lemma sum_bad :
    (∑ k, ∑ a, bad G p q z w v (part P s f k) (part Q t l k) a) =
    prob p q v P Q (fun i j u b => if s u = t b then failures G z w f l i j u b else 0) := by
  rw [sum_comm]
  simp only [bad,← Draw.sum,part,reject_group,prob]
  refine p.cong fun i => q.cong fun j => ?_
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  by_cases e : s u = t b
  · simp only [if_pos e,failures,Finset.sum_mul,ite_mul,zero_mul,one_mul]
  · simp [e]

variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
  [DecidableEq X] [DecidableEq Y] {δ r : ℝ}

/-- The conditional flag bound, in terms of the original joint answer distribution. -/
theorem flags (g : Free G) (ht : G.total ≠ 0) (hq : G.qValue ≤ 1-δ)
    (hd : 0 ≤ δ) (hr : 0 < r) (hu : r ≤ 1) (hv : BridgeJoin.sq v = 1)
    (h : Letters p z) (k : Letters q w) :
    let b := prob p q v P Q (fun _ _ u b => if s u = t b then 1 else 0)
    let d := prob p q v P Q (fun i j u b => if s u = t b then failures G z w f l i j u b else 0)
    Fintype.card O * (r*(1-r)*δ) * b - (1-r)*d ≤ 2*r*(1-b) := by
  have e := sum_le_sum (s := univ) fun a _ =>
    positions v g ht hq hd hr hu h k (pos P s a) (pos Q t a) (below P s a) (below Q t a)
      (part_pos P s f a) (part_pos Q t l a) (part_total P s f a) (part_total Q t l a)
  rw [sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,sum_add_distrib,
    sum_sub_distrib,sum_sub_distrib,← pair_sum_r,← pair_sum_l,mean_total,mean_total,pair_one,
    hv,pass,sum_bad] at e
  exact e.trans_eq (by ring)

end

/-! Sampling interface and the actual all-win verifier. -/
variable {D T O H X Y A B I J L R : Type}

/-- Indicator that all positions of the screen pass. -/
def hit (s : T → D) (b : D → Bool) : ℝ := if ∀ t, b (s t) = true then 1 else 0

/-- Number of failures on the complement. -/
def count [Fintype O] (u : O → D) (b : D → Bool) : ℝ :=
  ∑ a, if b (u a) then (0:ℝ) else 1

/-- Incidence inequality on a fixed outcome of the complete game. -/
structure Screen (H D T O : Type) [Fintype H] [Fintype O] (c : ℝ) where
  μ : Draw H
  see : H → T → D
  rest : H → O → D
  bound : ∀ b, μ.E (fun h => hit (see h) b * count (rest h) b) ≤
    c * (1-μ.E (fun h => hit (see h) b))

/-- Refreshing independent addresses inside a fixed restriction. -/
structure Refill [Fintype I] [Nonempty I] [Fintype X] [Nonempty X]
    (s : T → D) (u : O → D) (x : I → D → X) (L : Type) [Fintype L] where
  p : Draw L
  go : I → L → I
  fixed : ∀ i l t, x (go i l) (s t) = x i (s t)
  steady : ∀ f, (Draw.uniform I).E (fun i => p.E fun l => f (go i l)) =
    (Draw.uniform I).E f
  fresh : ∀ i, Letters p (fun a l => x (go i l) (u a))

/-- Boolean profile of all completed comparisons. -/
def profile (G : Game X Y A B) (x : I → D → X) (y : J → D → Y)
    (i : I) (j : J) (a : D → A) (b : D → B) (d : D) :=
  G.V (x i d) (y j d) (a d) (b d)

variable [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

/-- The whole power is a game on the two independent addresses. -/
def game (G : Game X Y A B) (x : I → D → X) (y : J → D → Y) :=
  freeGame fun i j a b => decide (∀ d, profile G x y i j a b d = true)

/-- Independent uniform questions make the constructed game free. -/
lemma uniform (V : I → J → A → B → Bool) : Free (freeGame V) := by
  intro i j
  rw [Game.μ,free_total,div_one]
  rfl

omit [Nonempty I] [Nonempty J] in
/-- Lift the base comparison to the all-coordinates acceptance predicate. -/
lemma comparison (G : Game X Y A B) (cmp : Comparison G)
    [Fintype D] (x : I → D → X) (y : J → D → Y) :
    Comparison (game G x y) := by
  obtain ⟨K,_,s,t,e⟩ := cmp
  refine ⟨D → K,inferInstance,fun i j a d => s (x i d) (y j d) (a d),
    fun i j b d => t (x i d) (y j d) (b d),?_⟩
  intro i j a b
  simp only [game,freeGame,profile,decide_eq_true_eq,e,funext_iff]

omit [Nonempty I] [Nonempty J] in
/-- Preserve the commuting witness data when lifting to all sites. -/
theorem mirrored (G : Game X Y A B) (m : Mirrors G.V)
    [Fintype D] (x : I → D → X) (y : J → D → Y) :
    Mirrors (game G x y).V := by
  obtain ⟨Z,E,_,S,u,w,f,g,e⟩ := m
  let l := Fintype.equivFin D
  refine ⟨_,_,_,S.pow (Fintype.card D),fun i a => u (x i (l.symm a)),
    fun j a => w (y j (l.symm a)),fun i a d => f (x i d) (a (l d)),
    fun j b d => g (y j d) (b (l d)),?_⟩
  intro i j a b h
  simp only [game,freeGame,decide_eq_true_eq,profile]
  intro d
  apply e
  simpa only [Equiv.symm_apply_apply] using S.proj h (l d)

end MIPStar.GapFormal.Power
