import Connes.GapFormal.FirstSeparate

/-! costtranscript.tex sec:sums. Exact claims at all 153 stages. -/
noncomputable section

namespace MIPStar.GapFormal.ScalePrice.First
open Signal (Draw)
open Wire Finset SumTest Power
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
local notation "Par" => (Draw.uniform F)
local notation "↑₂" => (algebraMap (ZMod 2) F)

section

omit [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
namespace Stage
/-- Prefix of the challenge vector before a stage. -/
abbrev Past (F : Type) (j : Fin 153) := Fin j.val → F
/-- Restrict the full vector to its prefix. -/
def past (j : Fin 153) (u : Wide.V F) : Past F j := fun i => u ⟨i.val,lt_trans i.isLt j.isLt⟩
/-- Coefficients of a reported polynomial of degree at most 68. -/
abbrev Report (F : Type) := Fin 69 → F

/-- All assignments of four-valued grid symbols. -/
abbrev Grid := Cells
/-- Grid assignments on the suffix starting at a node. -/
abbrev Rest (j : Fin 154) := {i : Fin 153 // j.val ≤ i.val} → Fin 4

/-- Identify the full grid with the suffix at node zero. -/
def firstGrid : Grid ≃ Rest 0 where
  toFun v i := v i
  invFun w i := w ⟨i,Nat.zero_le _⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Attach the current symbol to the remaining suffix. -/
def combine (j : Fin 153) (a : Fin 4) (v : Rest j.succ) : Rest j.castSucc :=
  fun i => if h : j.val+1 ≤ i.val.val then v ⟨i.val,h⟩ else a

/-- Split a suffix assignment into its next symbol and the rest. -/
def peel (j : Fin 153) : (Fin 4 × Rest j.succ) ≃ Rest j.castSucc where
  toFun v := combine j v.1 v.2
  invFun v := (v ⟨j,le_rfl⟩,fun i => v ⟨i.val,le_trans (Nat.le_succ _) i.property⟩)
  left_inv v := by
    refine Prod.ext ?_ (funext fun i => ?_)
    · exact dif_neg (Nat.not_succ_le_self _)
    · exact dif_pos i.property
  right_inv v := by
    funext i
    change combine j _ _ i = _
    unfold combine
    split
    · rfl
    · have m : i.val = j := Fin.ext (by have := i.property; simp at this; omega)
      exact congrArg v (Subtype.ext m.symm)

variable (E : Fin 4 ↪ F)
/-- Embed a complete symbol assignment in the field point space. -/
def grid (u : Grid) : Wide.V F := fun i => E (u i)

/-- Keep the fixed prefix and fill the remaining positions with grid symbols. -/
def fill (j : Fin 154) (z : Wide.V F) (w : Rest j) : Wide.V F :=
  fun i => if h : j.val ≤ i.val then E (w ⟨i,h⟩) else z i

/-- Sum over the possible remaining suffixes at a node. -/
def claims (f : Wide.V F → F) (z : Wide.V F) (j : Fin 154) := ∑ v : Rest j, f (fill E j z v)

/-- The first claim is the complete grid sum. -/
lemma initial (f : Wide.V F → F) (z : Wide.V F) : claims E f z 0 = ∑ u, f (grid E u) := by
  rw [claims,← firstGrid.sum_comp]
  refine sum_congr rfl fun i _ => congrArg f ?_
  funext j
  simp [fill,firstGrid,grid]

/-- The last claim evaluates the polynomial at the challenge point. -/
lemma terminal (f : Wide.V F → F) (z : Wide.V F) :
    claims E f z (Fin.last 153) = f z := by
  letI : IsEmpty {i : Fin 153 // (Fin.last 153).val ≤ i.val} :=
    ⟨fun i => (Nat.not_le.mpr i.val.isLt) i.property⟩
  rw [claims,Fintype.sum_unique]
  apply congrArg f
  funext i
  exact dif_neg (Nat.not_le.mpr i.isLt)

variable (E : Fin 4 ↪ F) (j : Fin 153) (z : Wide.V F) (v : Rest j.succ)

/-- Extend the prefix by zero to a full challenge vector. -/
def previous (j : Fin 153) (u : Past F j) : Wide.V F :=
  fun i => if h : i.val < j.val then u ⟨i.val,h⟩ else 0

/-- Insert a variable challenge between the prefix and the remaining suffix. -/
def replace (u : Past F j) (v : Rest j.succ) (t : F) :=
  Function.update (fill E j.succ (previous j u) v) j t

/-- Inserting the true challenge gives the next filled point. -/
lemma next_fill :
    replace E j (past j z) v (z j) = fill E j.succ z v := by
  funext i
  by_cases e : i = j
  · subst i
    simp [replace,fill]
  rw [replace,Function.update_of_ne e]
  unfold fill
  simp only [Fin.val_succ]
  split
  · rfl
  · have h : i.val < j.val := by omega
    simp only [previous,dif_pos h,past]

/-- Inserting each grid value recovers the previous filled point. -/
lemma prev_fill (a : Fin 4) :
    fill E j.castSucc z (combine j a v) = replace E j (past j z) v (E a) := by
  funext i
  by_cases e : i = j
  · subst i
    simp [replace,fill,combine]
  rw [replace,Function.update_of_ne e]
  by_cases h : i.val < j.val
  · have t : ¬ j.val+1 ≤ i.val := by omega
    simp only [fill,Fin.val_castSucc,Fin.val_succ,dif_neg t,dif_neg (not_le.mpr h),
      previous,dif_pos h,past]
  · have m : j.val < i.val := by omega
    simp only [fill,Fin.val_castSucc,Fin.val_succ,dif_pos m.le,
      dif_pos (show j.val+1 ≤ i.val from m),combine]

variable (f : Wide.V F → F)
/-- Sum over all suffixes leaving the current coordinate free. -/
def partialAt (u : Past F j) (t : F) := ∑ v : Rest j.succ, f (replace E j u v t)

/-- The next claim is the partial polynomial at the sampled challenge. -/
lemma current : claims E f z j.succ = partialAt E j f (past j z) (z j) := by
  simp only [claims,partialAt,next_fill]

/-- The prior claim is its sum over the four embedded values. -/
lemma prior : claims E f z j.castSucc = ∑ i, partialAt E j f (past j z) (E i) := by
  rw [claims,← (peel j).sum_comp,Fintype.sum_prod_type]
  simp only [peel,Equiv.coe_fn_mk,prev_fill,partialAt]

/-- A partial polynomial within the degree bound has a coefficient report. -/
theorem reportable (u : Past F j) (h : Individual 68 f) :
    ∃ a : Report F, ∀ t, evalAt (n:=68) t a = partialAt E j f u t := by
  exact Degree.letters (Degree.sum
    (v:=fun v t => f (replace E j u v t)) (fun v => h j (fill E j.succ (previous j u) v)))

end Stage

end

/-! costtranscript.tex prop:correction. A functional witness for the last high degree. -/
section
local notation "Pts" => (Draw.uniform (Wide.V F))

omit [CharP F 2] [Algebra (ZMod 2) F]
variable (q : Fintype.card F = 2^18)
include q

/-- A nonzero value and degree at most 2,295 along its lines bound the zero fraction by 0.009
(prop:correction). -/
theorem find_rare (u : Wide.V F) (f : Wide.V F → F)
    (h : ∀ d, Degree 2295 (fun t => f (Wide.shift u d t))) (k : f u ≠ 0) :
    (Pts).E (fun z => if f z = 0 then 1 else 0) ≤ 9/1000 := by
  let g (z) : ℝ := if f z = 0 then 1 else 0
  have j (d : F) : (Pts).E (fun x => g (Wide.shift u x d)) =
      (Pts).E g - (if 0 = d then (Pts).E g else 0) := by
    by_cases a : d = 0
    · simp only [a,Wide.shift,zero_smul,add_zero,g,if_neg k,Draw.const,if_true,sub_self]
    rw [if_neg (Ne.symm a),sub_zero]
    exact uniform_equiv (Wide.turn u a) g
  have z := (Pts).mono fun d => zero_bound q (h d)
    (show f (Wide.shift u d 0) ≠ 0 by simpa [Wide.shift] using k)
  change (Pts).E (fun d => (Par).E (fun t => g (Wide.shift u d t))) ≤ _ at z
  rw [Draw.flip] at z
  simp only [j,Draw.sub,Draw.const,Wide.diagonal q] at z
  change (Pts).E g ≤ _
  norm_num at z
  linarith only [z]

omit q [Fintype F] in
/-- Characterize degree at most 68 by interpolation at 69 distinct values (prop:correction). -/
lemma interp_iff (i : Fin 69 ↪ F) (f : F → F) :
    Degree 68 f ↔ ∀ x, f x = ∑ j, f (i j)*Degree.coeffAt i x j := by
  refine ⟨fun h => Degree.interp i h (by rw [Fintype.card_fin]; decide),fun h => ?_⟩
  rw [show f = fun x => ∑ j, f (i j)*Degree.coeffAt i x j from funext h]
  refine Degree.sum (v:=fun j x => f (i j)*Degree.coeffAt i x j) fun j => scale _ ?_
  have k := Degree.coeff_degree i j
  rw [Fintype.card_fin] at k
  exact k

variable (f : Wide.V F → F → F)
/-- A high-degree slice rarely becomes low degree under a random specialization
(prop:correction). -/
theorem rare_drop (h : ∀ x u t, Degree 2295 (fun y : F => f (Wide.shift x u y) t))
    (k : ∃ x, ¬Degree 68 (f x)) :
    (Pts).E (fun x => if Degree 68 (f x) then 1 else 0) ≤ 9/1000 := by
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 69) ≤ Fintype.card F by rw [q,Fintype.card_fin]; norm_num)
  obtain ⟨x,a⟩ := k
  rw [interp_iff i] at a
  push_neg at a
  obtain ⟨t,p⟩ := a
  let b (x : Wide.V F) := f x t-∑ j, f x (i j)*Degree.coeffAt i t j
  have m (u : Wide.V F) : Degree 2295 (fun y : F => b (Wide.shift x u y)) := by
    simp only [b,show ∀ x y : F, x-y=x+(-1)*y by intro x y; ring]
    exact (h x u t).add (scale _ (Degree.sum
      (v:=fun j y => f (Wide.shift x u y) (i j)*Degree.coeffAt i t j)
      (fun j => (h x u _).mul (Degree.const 0 _))))
  refine le_trans ((Pts).mono ?_) (find_rare q x b m (sub_ne_zero.mpr p))
  intro y
  by_cases l : Degree 68 (f y)
  · rw [if_pos l,if_pos (sub_eq_zero.mpr ((interp_iff i _).mp l t) : b y = 0)]
  rw [if_neg l]
  split <;> norm_num

end

/-! costtranscript.tex prop:correction. Degree control after prefix specialization. -/
namespace Stage
local notation "Pts" => (Draw.uniform (Wide.V F))

variable (E : Fin 4 ↪ F) (j : Fin 153)

omit [Fintype F] [Algebra (ZMod 2) F] [CharP F 2] in
/-- An affine change of prefix gives an affine change of the filled vector (prop:correction). -/
lemma affine_replace (u v : Wide.V F) (s : Rest j.succ) (t a : F) :
    replace E j (past j (Wide.shift u v a)) s t =
    Wide.shift (replace E j (past j u) s t) (previous j (past j v)) a := by
  funext i
  by_cases k : i = j
  · subst i
    simp [Wide.shift,replace,previous]
  simp only [Wide.shift,Pi.add_apply,Pi.smul_apply,smul_eq_mul,replace,Function.update_of_ne k]
  by_cases e : i.val < j.val
  · have h : ¬j.val+1 ≤ i.val := by omega
    simp only [fill,Fin.val_succ,dif_neg h,previous,dif_pos e,past,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul]
  have h : j.val+1 ≤ i.val := by omega
  simp only [fill,Fin.val_succ,dif_pos h,previous,dif_neg e,mul_zero,add_zero]

variable (r : Root F) (e : Frame F)
variable (c : Check) (d : Bool) (p : Pair F)

variable (w : Weight F) (l : Wide.Outcome F)

/-- True partial sums of the decoded payload at all nodes (prop:correction). -/
def truth (z : Wide.V F) := claims r.sym (polyH r e c d p w l) z
/-- Partial polynomial of the decoded payload at a specified stage (prop:correction). -/
def slice (j : Fin 153) (z : Wide.V F) :=
  partialAt r.sym j (polyH r e c d p w l) (past j z)

/-- The partial polynomial has degree at most 1839 (prop:correction). -/
lemma degree (z : Wide.V F) : Degree 1839 (slice r e c d p w l j z) :=
  Degree.sum (v:=fun v t => polyH r e c d p w l (replace r.sym j (past j z) v t))
    (fun v => axis r e c d p w l j (fill r.sym j.succ (previous j (past j z)) v))

/-- Varying the earlier challenges gives degree at most 2295 along lines (prop:correction). -/
lemma prev_degree (u v : Wide.V F) (t : F) :
    Degree 2295 (fun a : F => slice r e c d p w l j (Wide.shift u v a) t) := by
  simp only [slice,partialAt,affine_replace]
  exact Degree.sum (v:=fun s a => polyH r e c d p w l
    (Wide.shift (replace r.sym j (past j u) s t) (previous j (past j v)) a))
    (fun _ => line r e c d p w l _ _)

/-- A stage with excess degree rarely loses it at a random prefix (prop:correction). -/
theorem hidden (q : Fintype.card F = 2^18)
    (h : ∃ z, ¬Degree 68 (slice r e c d p w l j z)) :
    (Pts).E (fun z => if Degree 68 (slice r e c d p w l j z) then 1 else 0) ≤ 9/1000 :=
  rare_drop q _ (prev_degree j r e c d p w l) h

end Stage

end MIPStar.GapFormal.ScalePrice.First

/-! costtranscript.tex prop:correction. The information used from the intermediate sum-check. -/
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

/-- The 153 sum-check stages (prop:correction). -/
abbrev Step := Fin 153
/-- The 154 nodes including the initial and terminal claims (prop:correction). -/
abbrev Node := Fin 154
/-- Challenge point and polynomial hash key (prop:correction). -/
abbrev Packet (F : Type) := Wide.V F × Report F
/-- Node claims together with a hash response for each stage (prop:correction). -/
abbrev Chain (F : Type) := (Node → F) × (Step → F)
/-- Two adjacent claims and the accompanying hash value (prop:correction). -/
abbrev Triple (F : Type) := (F × F) × F

/-- Sum a univariate function over the four legal grid values (prop:correction). -/
def checksum (E : Fin 4 ↪ F) (f : F → F) := ∑ i, f (E i)
/-- Read the adjacent claims and hash from one transcript (prop:correction). -/
def triple (j : Step) (a : Chain F) : Triple F := ((a.1 j.castSucc,a.1 j.succ),a.2 j)
/-- Evaluate the two claims and secret linear hash of a coefficient report (prop:correction). -/
def supply (E : Fin 4 ↪ F) (t : F) (k v : Report F) : Triple F :=
  ((checksum E (fun t => evalAt (n:=68) t v),evalAt (n:=68) t v),Power.linear k v)

/-- Partial sums and degree properties needed to check transcript corrections (prop:correction). -/
structure Rules (F G : Type) [Field F] [Fintype F] where
  alphabet : Fin 4 ↪ F
  ok : G → Bool
  y : Wide.V F → Node → G → F
  poly : Step → Wide.V F → G → F → F
  input : ∀ j z g, y z j.castSucc g = checksum alphabet (poly j z g)
  output : ∀ j z g, y z j.succ g = poly j z g (z j)
  same : ∀ j z t g, poly j (Function.update z j t) g = poly j z g
  degree : ∀ j z g, Degree 1839 (poly j z g)
  hide : ∀ j g, (∃ z, ¬Degree 68 (poly j z g)) →
    (Draw.uniform (Wide.V F)).E (fun z => if Degree 68 (poly j z g) then 1 else 0) ≤ 9/1000

omit [Fintype F] [Field F] in
/-- Changing the current challenge leaves its prefix unchanged (prop:correction). -/
lemma past_update (j : Step) (z : Wide.V F) (t : F) :
    past j (Function.update z j t) = past j z := by
  funext i
  exact Function.update_of_ne (show (⟨i.val,lt_trans i.isLt j.isLt⟩ : Step) ≠ j by
    exact fun k => (Nat.ne_of_lt i.isLt) (congrArg Fin.val k)) t z

variable [CharP F 2] [Algebra (ZMod 2) F] (r : Root F) (e : Frame F)
  (c : Check) (d : Bool) (p : First.Pair F) (w : First.Weight F)

/-- Instantiate the transcript rules with the decoded payload and actual grid sums
(prop:correction). -/
def rules (q : Fintype.card F = 2^18) : Rules F (Wide.Outcome F) where
  alphabet := r.sym
  ok := Option.isSome
  y z i l := truth r e c d p w l z i
  poly j z l := slice r e c d p w l j z
  input j z l := prior r.sym j z (polyH r e c d p w l)
  output j z l := current r.sym j z (polyH r e c d p w l)
  same j z t l := by simp only [slice,past_update]
  degree j z l := degree j r e c d p w l z
  hide j l := hidden j r e c d p w l q

end

/-! costtranscript.tex prop:correction. Record the final stage of excess degree. -/
namespace Rules

variable (s : Rules F G) (g : G)

/-- Stages whose true polynomial can exceed the honest degree bound (prop:correction). -/
def large : Finset Step := univ.filter fun j => ∃ z, ¬Degree 68 (s.poly j z g)
/-- Node following the final excessive stage or the initial node if there is none
(prop:correction). -/
def start := if h : (s.large g).Nonempty then ((s.large g).max' h).val+1 else 0
/-- Successful label with at least one excessive stage (prop:correction). -/
def high : Bool := s.ok g && decide (0 < s.start g)

/-- A positive starting index identifies the last excessive stage (prop:correction). -/
lemma latest (k : 0 < s.start g) : ∃ j ∈ s.large g, s.start g = j.val+1 := by
  unfold start at k ⊢
  split
  next h => exact ⟨_,max'_mem _ h,rfl⟩
  next h => rw [dif_neg h] at k; omega

/-- Every excessive stage ends by the starting node (prop:correction). -/
lemma large_le (j : Step) (k : j ∈ s.large g) : j.val+1 ≤ s.start g := by
  have a : (s.large g).Nonempty := ⟨j,k⟩
  rw [start,dif_pos a]
  exact Nat.succ_le_succ (Fin.le_def.mp (le_max' _ _ k))

/-- Stages after the final excessive one satisfy the honest degree bound (prop:correction). -/
lemma short (j : Step) (h : s.start g ≤ j.val) (z : Wide.V F) :
    Degree 68 (s.poly j z g) := by
  by_contra e
  have k := s.large_le g j (mem_filter.mpr ⟨mem_univ _,z,e⟩)
  omega

/-- The last excessive stage becomes low degree at this challenge prefix (prop:correction). -/
def lostHigh (z : Wide.V F) : Prop :=
  s.high g ∧ ∀ j : Step, s.start g = j.val+1 → Degree 68 (s.poly j z g)

/-- Bound the probability of missing the final excessive degree (prop:correction). -/
theorem rare :
    (Pts).E (fun z => if s.lostHigh g z then 1 else 0) ≤
      9/1000*(if s.high g then 1 else 0) := by
  by_cases k : s.high g = true
  · obtain ⟨j,i,l⟩ := s.latest g (of_decide_eq_true (Bool.and_eq_true_iff.mp k).2)
    rw [if_pos k,mul_one]
    refine le_trans ((Pts).mono ?_) (s.hide j g (mem_filter.mp i).2)
    intro z
    by_cases a : s.lostHigh g z
    · rw [if_pos a,if_pos (a.2 j l)]
    rw [if_neg a]
    split <;> norm_num
  simp [lostHigh,k,Draw.const]

/-! costtranscript.tex. Incoming events depend only on the prefix and the prior claim (sec:sums). -/

/-- Require a correction for an incoming wrong claim or the final excessive stage. -/
def need (j : Step) (z : Wide.V F) (x : F) : Prop :=
  s.ok g ∧ ((s.start g ≤ j.val ∧ s.y z j.castSucc g ≠ x) ∨
    (s.start g = j.val+1 ∧ ¬ Degree 68 (s.poly j z g)))

/-- A needed correction followed by a correct outgoing claim. -/
def edge (j : Step) (z : Wide.V F) (b : F × F) : Prop :=
  s.need g j z b.1 ∧ s.y z j.succ g = b.2

/-- A successful label accompanied by a wrong node claim. -/
def bad (z : Wide.V F) (a : Chain F) (i : Node) : Prop :=
  s.ok g ∧ s.y z i g ≠ a.1 i

/-- The need for correction is independent of the current challenge. -/
lemma before (j : Step) (z : Wide.V F) (x t : F) :
    s.need g j (Function.update z j t) x = s.need g j z x := by
  simp only [need,s.input,s.same]

/-- A needed correction without a correcting edge leaves a wrong outgoing claim. -/
lemma later (j : Step) (z : Wide.V F) (a : Chain F)
    (h : s.need g j z (a.1 j.castSucc)) (k : ¬s.edge g j z (triple j a).1) :
    s.start g ≤ j.succ.val ∧ s.bad g z a j.succ := by
  refine ⟨?_,h.1,fun e => k ⟨h,e⟩⟩
  rcases h.2 with b|b <;> simp only [Fin.val_succ] <;> omega

/-- Detect either a false terminal claim or a correcting edge. -/
def stop (z : Wide.V F) (a : Chain F) : Prop :=
  s.bad g z a (Fin.last 153) ∨ ∃ j, s.edge g j z (triple j a).1

/-- A wrong claim after the starting node forces a terminal error or correction. -/
lemma persist (z : Wide.V F) (a : Chain F) (i : Node)
    (w : s.start g ≤ i.val) (b : s.bad g z a i) : s.stop g z a := by
  induction i using Fin.reverseInduction with
  | last => exact Or.inl b
  | cast j ih =>
    have h : s.need g j z (a.1 j.castSucc) := ⟨b.1,Or.inl ⟨w,b.2⟩⟩
    by_cases k : s.edge g j z (triple j a).1
    · exact Or.inr ⟨j,k⟩
    exact (s.later g j z a h k).elim ih

/-- Every required correction leads to a detected event. -/
theorem cover (z : Wide.V F) (a : Chain F) (j : Step)
    (h : s.need g j z (a.1 j.castSucc)) : s.stop g z a := by
  by_cases k : s.edge g j z (triple j a).1
  · exact Or.inr ⟨j,k⟩
  exact (s.later g j z a h k).elim (s.persist g z a j.succ)

/-- Excess degree forces detection unless specialization hides it. -/
theorem cover_high (z : Wide.V F) (a : Chain F) (h : s.high g) :
    s.stop g z a ∨ s.lostHigh g z := by
  by_cases k : s.lostHigh g z
  · exact Or.inr k
  have t : ¬∀ j : Step, s.start g = j.val+1 → Degree 68 (s.poly j z g) := fun i => k ⟨h,i⟩
  push_neg at t
  obtain ⟨j,e,v⟩ := t
  exact Or.inl (s.cover g z a j ⟨(Bool.and_eq_true_iff.mp h).1,Or.inr ⟨e,v⟩⟩)

/-- A false initial claim forces detection except for a hidden degree drop. -/
theorem cover_first (z : Wide.V F) (a : Chain F) (h : s.bad g z a 0) :
    s.stop g z a ∨ s.lostHigh g z := by
  by_cases k : 0 < s.start g
  · exact s.cover_high g z a (by simp [high,h.1,k])
  exact Or.inl (s.persist g z a 0 (Nat.le_of_not_gt k) h)

end Rules

end MIPStar.GapFormal.ScalePrice.First.Stage
