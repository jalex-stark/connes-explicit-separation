import Connes.GapFormal.RollNeed

/-! costtranscript.tex prop:correction. Resampling and the individual root charge. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First.Stage
open Signal (Draw)
open Wire Finset SumTest
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {F G L : Type} [Field F] [Fintype F]
local notation "Pts" => (Draw.uniform (Wide.V F))
local notation "Par" => (Draw.uniform F)
local notation "Keys" => (Draw.uniform (Report F))

section

/-- Exchange the current coordinate with a fresh field element (prop:correction). -/
def changeAt (j : Step) (a : Wide.V F × F) : Wide.V F × F :=
  (Function.update a.1 j a.2,a.1 j)

omit [Field F] [Fintype F] in
/-- Swapping in the fresh challenge is an involution (prop:correction). -/
lemma changeAt_inv (j : Step) : Function.Involutive (changeAt (F:=F) j) := by
  intro a
  simp [changeAt,Function.update_idem]

/-- Replacing a coordinate by a uniform field element preserves the law (prop:correction). -/
theorem refresh (j : Step) (v : Wide.V F → ℝ) :
    (Pts).E (fun z => (Par).E fun t => v (Function.update z j t)) = (Pts).E v := by
  have e := exchange (Function.Involutive.toPerm _ (changeAt_inv (F:=F) j)) (fun z => v z.1)
  simpa only [Draw.const] using e

/-- Compute the incoming sum and outgoing evaluation of one reported polynomial
(prop:correction). -/
def readPair (E : Fin 4 ↪ F) (t : F) (v : Report F) : F × F :=
  (checksum E (fun t => evalAt (n:=68) t v),evalAt (n:=68) t v)

/-- Bound agreement of distinct polynomials by their degree over the field size
(prop:correction). -/
lemma roots {f h : F → F} {n : ℕ} (q : Fintype.card F = 2^18)
    (d : Degree n f) (e : Degree n h) (ne : f ≠ h) :
    (Par).E (fun t => if f t = h t then 1 else 0) ≤ n/262144 := by
  have b : Degree n (fun x => f x-h x) := by
    obtain ⟨a,ha,r⟩ := d
    obtain ⟨c,hc,s⟩ := e
    exact ⟨a-c,(Polynomial.natDegree_sub_le ..).trans (max_le ha hc),
      fun x => by rw [Polynomial.eval_sub,r,s]⟩
  obtain ⟨t,l⟩ := Function.ne_iff.mp ne
  simpa only [sub_eq_zero] using zero_bound q b (a:=t) (sub_ne_zero.mpr l)
namespace Rules
variable (s : Rules F G) (g : G)

/-- Root allowance at the last excessive stage and at all other stages (prop:correction). -/
def rate (j : Step) : ℝ := if s.start g = j.val+1 then 1839/262144 else 68/262144

/-- The root allowance is nonnegative (prop:correction). -/
lemma rate_pos (j : Step) : 0 ≤ s.rate g j := by unfold rate; split <;> norm_num

/-- Bound the chance of one correcting edge after resampling its challenge (prop:correction). -/
theorem individual (q : Fintype.card F = 2^18) (j : Step) (z : Wide.V F) (v : Report F) :
    (Par).E (fun t => if s.edge g j (Function.update z j t) (readPair s.alphabet t v)
      then 1 else 0) ≤ s.rate g j *
        (if s.need g j z (checksum s.alphabet (fun t => evalAt (n:=68) t v)) then 1 else 0) := by
  let f := fun t => evalAt (n:=68) t v
  have d : Degree 68 f := ⟨Wire.poly (n:=68) v,poly_degree (n:=68) v,fun _ => rfl⟩
  simp only [edge,readPair,s.before,s.output,s.same,Function.update_self]
  split_ifs with k
  · simp only [k,true_and,mul_one]
    unfold rate
    rcases k.2 with h|h
    · rw [if_neg (by omega)]
      have ne : s.poly j z g ≠ f := fun i => h.2 (by rw [s.input,i])
      simpa only [Nat.cast_ofNat] using roots q (s.short g j h.1 z) d ne
    · rw [if_pos h.1]
      have ne : s.poly j z g ≠ f := fun i => h.2 (i.symm ▸ d)
      simpa only [Nat.cast_ofNat] using roots q (s.degree j z g) (d.mono (by decide)) ne
  simp [k,Draw.const]

end Rules

end

/-! costtranscript.tex. Cross terms in a grouping by measured claims (sec:sums). -/
section
open HS Matrix Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgePath Real

variable {ι κ A B P : Type} [Fintype ι] [Fintype κ] [Fintype A] [Fintype B] [Fintype P]

section

/-- Real indicator of a proposition. -/
def tag (p : Prop) : ℝ := if p then 1 else 0

/-- Indicators are nonnegative. -/
lemma tag_nn (p : Prop) : 0 ≤ tag p := by unfold tag; split <;> norm_num

/-- Implication bounds the corresponding indicators. -/
lemma tag_le {p q : Prop} (h : p → q) : tag p ≤ tag q := by
  by_cases k : p
  · simp [tag,k,h k]
  simpa only [tag,if_neg k] using tag_nn q

variable [DecidableEq A] (f : P → A) (b : A → Prop) (V : P → Matrix κ ι ℂ)

/-- Sum squared norms after grouping reports by their observed claims. -/
def grouped := ∑ a, tag (b a)*sqF (∑ i, if f i = a then V i else 0)
/-- Sum the individual squared norms before grouping. -/
def separate := ∑ i, tag (b (f i))*sqF (V i)

/-- Grouped cost is nonnegative. -/
lemma grouped_nn : 0 ≤ grouped f b V :=
  sum_nonneg fun _ _ => mul_nonneg (tag_nn _) (sqF_nn _)

/-- Enlarging the accepted event increases grouped cost. -/
lemma grouped_mono {b c : A → Prop} (h : ∀ a, b a → c a) :
    grouped f b V ≤ grouped f c V :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (tag_le (h a)) (sqF_nn _)

/-- Expand a squared norm of a sum into all cross terms. -/
lemma cross (W : P → Matrix κ ι ℂ) :
    sqF (∑ i, W i) = ∑ i, ∑ j, dot (W i) (W j) := by
  simp only [sqF,dot,conjTranspose_sum,Matrix.sum_mul,Matrix.mul_sum,tr_sum]
  rw [sum_comm]

/-- Keep precisely the cross terms of reports in the same accepted group. -/
theorem expand_group :
    grouped f b V = ∑ i, ∑ j, if f i = f j then tag (b (f i))*dot (V i) (V j) else 0 := by
  simp only [grouped,cross,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single (f i)]
  · rw [if_pos rfl]
    by_cases h : f i = f j
    · rw [if_pos h.symm,if_pos h]
    simp [Ne.symm h,h,dot,tr]
  · intro a _ ha
    simp [Ne.symm ha,dot,tr]
  · simp

end

/-! costtranscript.tex prop:correction. Exact pairwise cross terms for the secret key. -/
section

/-- Collision probability for the secret linear hash (prop:correction). -/
def chi : ℝ := 1/262144

/-- Compute the expected contribution of one report pair under hashing (prop:correction). -/
lemma charge (q : Fintype.card F = 2^18) (i j : Report F) (x : ℝ) :
    (Keys).E (fun k => if Power.linear k i = Power.linear k j then x else 0) =
    (1-chi)*(if i = j then x else 0) + chi*x := by
  by_cases h : i = j
  · simp only [h,ite_true,Draw.const]
    ring
  have m := congrArg (· * x) (linear_collision q h)
  rw [if_neg h,mul_zero,zero_add,chi]
  simpa only [← Draw.scale',ite_mul,one_mul,zero_mul] using m

variable [DecidableEq A] (f : Report F → A) (b : A → Prop) (V : Report F → Matrix κ ι ℂ)

/-- Split the expected grouped norm into diagonal and collision contributions (prop:correction). -/
theorem hash (q : Fintype.card F = 2^18) :
    (Keys).E (fun k => grouped (fun i => (f i,Power.linear k i)) (fun a => b a.1) V) =
      (1-chi)*separate f b V + chi*grouped f b V := by
  have h (i : Report F) : tag (b (f i))*sqF (V i) =
      ∑ j, if i = j then tag (b (f i))*dot (V i) (V j) else 0 := by simp [sqF]
  simp only [expand_group,Prod.mk.injEq,Draw.sum,separate,h,Finset.mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases k : f i = f j
  · simp only [k,true_and,ite_true]
    exact charge q i j _
  have l : i ≠ j := fun e => k (congrArg f e)
  simp [k,l,Draw.const]

end

/-! Resolving the hash and the new challenge in that order (sec:sums). -/
namespace Rules

variable (s : Rules F G) (g : G)

/-- Test whether the incoming component of the supplied pair requires correction. -/
def ask (j : Step) (z : Wide.V F) (a : F × F) := s.need g j z a.1

variable (j : Step) (z : Wide.V F) (V : Report F → Matrix κ ι ℂ)
local notation "fresh" => (fun t => Function.update z j t)
local notation "pairAt" => (readPair s.alphabet)

/-- Bound the ungrouped correction contribution with the fresh challenge. -/
lemma solo (q : Fintype.card F = 2^18) :
    (Par).E (fun t => separate (pairAt t) (s.edge g j (fresh t)) V) ≤
      s.rate g j*(Par).E (fun t => separate (pairAt t) (s.ask g j (fresh t)) V) := by
  simp only [separate,Draw.sum,Finset.mul_sum]
  refine sum_le_sum fun v _ => ?_
  simp only [Draw.scale',ask,readPair,before,Draw.const,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (s.individual g q j z v) (sqF_nn _)

/-- Combine the individual root test with the secret hash estimate. -/
theorem secret (q : Fintype.card F = 2^18) :
    (Par).E (fun t => (Keys).E fun k => grouped (supply s.alphabet t k)
      (fun a => s.edge g j (fresh t) a.1) V) ≤
    (Par).E (fun t => (Keys).E fun k =>
      s.rate g j*grouped (supply s.alphabet t k) (fun a => s.ask g j (fresh t) a.1) V +
      chi*grouped (pairAt t) (s.ask g j (fresh t)) V) := by
  have resolve (t : F) (b : F × F → Prop) :
      (Keys).E (fun k => grouped (supply s.alphabet t k) (fun a => b a.1) V) =
      (1-chi)*separate (pairAt t) b V+chi*grouped (pairAt t) b V :=
    Stage.hash (pairAt t) b V q
  simp only [Draw.add,Draw.const,Draw.scale,resolve]
  rw [mul_add (s.rate g j),mul_left_comm (s.rate g j) (1-chi)]
  refine add_le_add (le_add_of_le_of_nonneg
    (mul_le_mul_of_nonneg_left (s.solo g j z V q) (by norm_num [chi])) ?_) ?_
  · exact mul_nonneg (s.rate_pos g j) (mul_nonneg (by norm_num [chi])
      ((Par).nn fun _ => grouped_nn _ _ _))
  · exact mul_le_mul_of_nonneg_left ((Par).mono fun t =>
      grouped_mono _ _ (fun _ h => h.1)) (by norm_num [chi])

end Rules

end

/-! Label-weighted arrays on the two sides of the comparison (sec:sums). -/
open HS Matrix Connes.Dinur Connes.Dinur.Bridge
open Connes.Dinur.BridgePath Real

variable {ι κ A B P : Type} [Fintype ι] [Fintype κ] [Fintype A] [Fintype B] [Fintype P]

section
variable [DecidableEq ι] [DecidableEq κ] [Fintype G] [Fintype L]
  (D : Projectors L κ) (C : Projectors P ι) (K : Projectors G ι) (Y : Matrix κ ι ℂ)

/-- Weighted sum of squared blocks for opposite measurements. -/
def bill (w : G → L → ℝ) :=
  ∑ g, ∑ l, w g l*sqF (D.E l*Y*K.E g)

/-- Weighted sum after two successive measurements on one side. -/
def seqCost (w : G → P → ℝ) :=
  ∑ g, ∑ i, w g i*sqF (Y*C.E i*K.E g)

/-- Nonnegative weights give nonnegative opposite cost. -/
lemma bill_nn {w : G → L → ℝ} (h : ∀ g l, 0 ≤ w g l) : 0 ≤ bill D K Y w :=
  sum_nonneg fun g _ => sum_nonneg fun l _ => mul_nonneg (h g l) (sqF_nn _)

omit [DecidableEq κ] in
/-- Nonnegative weights give nonnegative sequential cost. -/
lemma seq_nn {w : G → P → ℝ} (h : ∀ g i, 0 ≤ w g i) : 0 ≤ seqCost C K Y w :=
  sum_nonneg fun g _ => sum_nonneg fun i _ => mul_nonneg (h g i) (sqF_nn _)

variable [DecidableEq A]

/-- Pull a coarse opposite measurement back to its original outcomes. -/
lemma bill_coarse (f : L → A) (w : G → A → ℝ) :
    bill (HS.coarse D f) K Y w = bill D K Y (fun g l => w g (f l)) := by
  refine sum_congr rfl fun g _ => ?_
  simp only [Matrix.mul_assoc,HS.coarse,group_l,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  simp [mul_ite]

omit [DecidableEq κ] in
/-- Express the sequential cost of a coarse measurement by grouped blocks. -/
lemma seq_coarse (f : P → A) (b : G → A → Prop) (w : G → ℝ) :
    seqCost (HS.coarse C f) K Y (fun g a => w g*tag (b g a)) =
    ∑ g, w g*grouped f (b g) (fun i => Y*C.E i*K.E g) := by
  simp only [seqCost,grouped,Finset.mul_sum,mul_assoc]
  refine sum_congr rfl fun g _ => sum_congr rfl fun a _ => ?_
  simp only [HS.coarse,BridgeHybrid.group,BridgeHybrid.part,Matrix.mul_sum,Matrix.sum_mul]
  congr 3
  refine sum_congr rfl fun i _ => ?_
  split <;> simp

/-- Identify the indicator-weighted cost with the corresponding event mass. -/
lemma bill_mass (b : G → L → Prop) :
    bill D K Y (fun g l => tag (b g l)) = mass D K Y (fun l g => decide (b g l)) := by
  rw [bill,sum_comm]
  simp only [tag,ite_mul,one_mul,zero_mul,mass,decide_eq_true_eq]

end

/-! costtranscript.tex prop:correction. Fixed-state transport to the prefix side. -/
section
variable [DecidableEq ι] [DecidableEq κ] [Fintype G] [Fintype L]
  (D : Projectors A κ) (C : Projectors A ι) (K : Projectors G ι) (Y : Matrix κ ι ℂ)

/-- Move the weighted comparison to the prefix side at a cost of root disagreement
(prop:correction). -/
theorem front (b : G → A → Prop) :
    √(bill D K Y (fun g a => tag (b g a))) ≤
      √(seqCost C K Y (fun g a => tag (b g a)))+√(wrong D C Y) := by
  let R := fun a => BridgeWalsh.select K (fun g => decide (b g a))
  have h := forward_frame D C Y (R:=R) (fun _ => choose_orth _ _) Y (Q:=1)
    ⟨conjTranspose_one,Matrix.one_mul _⟩ (by simp)
  rw [Matrix.one_mul,aligned_loss] at h
  have k : bill D K Y (fun g a => tag (b g a)) = HS.frame D Y R := by
    rw [bill,sum_comm]
    simp only [HS.frame,R,resolve_selected,tag,ite_mul,one_mul,zero_mul,decide_eq_true_eq]
  rw [k]
  refine h.trans (add_le_add_left (sqrt_le_sqrt ?_) _)
  rw [seqCost,sum_comm]
  refine sum_le_sum fun a _ => ?_
  have m := proj_left (orth D a) (Y*C.E a*R a)
  simpa only [← Matrix.mul_assoc,R,resolve_selected,tag,ite_mul,one_mul,zero_mul,
    decide_eq_true_eq] using m

/-! Weighted return, with no commutation of the two prefix-side projectors. -/

/-- Combine two pairs of root costs by the Euclidean triangle inequality (sec:sums). -/
lemma pairTriangle {x y a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (u : √x ≤ √a+√c) (v : √y ≤ √b+√d) : √(x+y) ≤ √(a+b)+√(c+d) := by
  have k := Signal.sum_triangle (T:=Bool) (h:=fun t => if t then x else y)
    (f:=fun t => if t then a else b) (g:=fun t => if t then c else d)
    (by rintro (_|_) <;> simp [ha,hb]) (by rintro (_|_) <;> simp [hc,hd])
    (by rintro (_|_) <;> simp [(sqrt_le_iff.mp u).2,(sqrt_le_iff.mp v).2])
  simpa only [Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false] using k

/-- Return a weighted sequential comparison without commuting its two measurements (sec:sums). -/
theorem back {w : G → A → ℝ} {m : ℝ}
    (hm : 0 ≤ m) (hw : ∀ g a, 0 ≤ w g a) (h : ∀ g a, w g a ≤ m) :
    √(seqCost C K Y w) ≤ √(bill D K Y w)+√(m*(2*wrong D C Y)) := by
  rw [seqCost,bill,sum_comm,sum_comm (f:=fun g a => w g a*sqF (D.E a*Y*K.E g)),
    ← read_difference,Finset.mul_sum]
  refine Signal.sum_triangle
    (fun _ => sum_nonneg fun _ _ => mul_nonneg (hw _ _) (sqF_nn _))
    (fun _ => mul_nonneg hm (sqF_nn _)) ?_
  intro a
  rw [← resolve_r K (D.E a*Y-Y*C.E a),Finset.mul_sum]
  suffices l : √(∑ g, w g a*sqF (Y*C.E a*K.E g)) ≤
      √(∑ g, w g a*sqF (D.E a*Y*K.E g)) +
      √(∑ g, m*sqF ((D.E a*Y-Y*C.E a)*K.E g)) from (sqrt_le_iff.mp l).2
  refine Signal.sum_triangle (fun _ => mul_nonneg (hw _ _) (sqF_nn _))
    (fun _ => mul_nonneg hm (sqF_nn _)) ?_
  intro g
  have e := mul_le_mul_of_nonneg_left
    (pay_diff (Y*C.E a*K.E g) (D.E a*Y*K.E g)) (hw g a)
  rw [← Matrix.sub_mul,← sq_sqrt (hw g a),← mul_pow,mul_add,sq_sqrt (hw g a)] at e
  rw [sqrt_mul (hw _ _),sqrt_mul hm]
  refine e.trans ?_
  gcongr
  exact h _ _

end

/-! Forgetting a hash can only decrease the disagreement (sec:sums). -/
variable [DecidableEq ι] [DecidableEq κ] [Fintype G] [Fintype L]
  (D : Projectors L κ) (C : Projectors P ι) (K : Projectors G ι) (Y : Matrix κ ι ℂ)

/-- A pointwise larger weight increases the opposite cost. -/
lemma bill_mono {v w : G → L → ℝ} (h : ∀ g l, v g l ≤ w g l) :
    bill D K Y v ≤ bill D K Y w :=
  sum_le_sum fun g _ => sum_le_sum fun l _ =>
    mul_le_mul_of_nonneg_right (h g l) (sqF_nn _)

variable [DecidableEq A]
/-- Pull grouping of the right outcomes back into the cost weights. -/
lemma bill_right (f : P → A) (w : A → L → ℝ) :
    bill D (HS.coarse C f) Y w = bill D C Y (fun i l => w (f i) l) := by
  simp only [bill,HS.coarse,group_r,Finset.mul_sum]
  rw [sum_comm,sum_comm (f:=fun i l => w (f i) l*sqF (D.E l*Y*C.E i))]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp [mul_ite]

/-- Disagreement is the cost with the inequality indicator. -/
lemma wrong_eq (R : Projectors A κ) (S : Projectors A ι) :
    wrong R S Y = bill R S Y (fun g l => tag (l ≠ g)) := by
  rw [wrong,bill,sum_comm,← resolve_l R Y,← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← resolve_r S (R.E a*Y),sub_eq_iff_eq_add]
  have w (b : A) (x : ℝ) : tag (a ≠ b)*x+(if a = b then x else 0) = x := by
    by_cases h : a = b <;> simp [tag,h]
  conv_lhs => arg 2; ext b; rw [← w b (sqF (R.E a*Y*S.E b))]
  simp [sum_add_distrib]

/-- Express disagreement of two grouped measurements in the original outcomes. -/
theorem wrong_bill (f : L → A) (e : P → A) :
    wrong (HS.coarse D f) (HS.coarse C e) Y =
      bill D C Y (fun i l => tag (f l ≠ e i)) := by
  rw [wrong_eq,bill_coarse,bill_right]

/-- Forgetting the hash coordinate can only reduce disagreement. -/
theorem forget [DecidableEq B] (f : L → A) (e : P → A) (u : A → B) :
    wrong (HS.coarse D (fun l => u (f l))) (HS.coarse C (fun i => u (e i))) Y ≤
    wrong (HS.coarse D f) (HS.coarse C e) Y := by
  rw [wrong_bill,wrong_bill]
  exact bill_mono D C Y fun _ _ => tag_le fun n h => n (congrArg u h)

end MIPStar.GapFormal.ScalePrice.First.Stage
