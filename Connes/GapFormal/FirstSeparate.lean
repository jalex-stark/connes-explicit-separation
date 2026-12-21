import Connes.GapFormal.FirstSelector

/-! costfirst.tex. Honest extensions and extraction from arbitrary decoder outputs (sec:intermediate). -/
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
variable (r : Root F) (e : Frame F)
local notation "Pts" => (Draw.uniform (Wide.V F))

/-- Default zero label for a failed decoding. -/
def empty : Wide.Label F := ⟨fun _ => 0,fun _ _ => Degree.const _ _⟩
/-- Choose the decoded label with zero as the fallback. -/
def label (l : Wide.Outcome F) := l.getD empty
/-- Evaluate the selected label on a raw point. -/
def read (l : Wide.Outcome F) (z : Wide.V F) := (label l).val z
/-- Extract a four-valued answer at each encoded position. -/
def recover (l : Wide.Outcome F) (s : Seed.Domain F) :=
  Function.invFun r.sym (read l (grid r (cellOf e s)))
/-- Interpolate a record from its values on the product grid. -/
def honest (a : Record F) (z : Wide.V F) :=
  ∑ x, mark (grid r x) z*r.sym (a (position e x))

omit [Fintype F]

/-- The interpolated record satisfies the raw line degree bound. -/
lemma legal (a : Record F) : Wide.Legal (honest r e a) := by
  intro d y
  have k (i) : Degree 1 (fun t : F => Wide.shift y d t i) := by
    simp only [Wide.shift,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact (Degree.const 1 _).add (Wide.linear _)
  exact Degree.sum (v:=fun x t => mark (grid r x) (Wide.shift y d t)*r.sym (a (position e x)))
    (fun x => (mark_path _ _ k).mul (Degree.const 0 _))

/-- Each coordinate has degree at most three in the honest interpolation. -/
lemma honest_ind (a : Record F) : Individual 3 (honest r e a) := by
  intro i z
  exact Degree.sum (v:=fun x t => mark (grid r x) (Function.update z i t)*r.sym (a (position e x)))
    (fun x => (mark_small _ i z).mul (Degree.const 0 _))

/-- Package the honest interpolation as a legal label. -/
def encode (a : Record F) : Wide.Label F := ⟨honest r e a,legal r e a⟩

/-- On the grid the extension gives the encoded record symbol. -/
lemma agrees (a : Record F) (x : Cells) :
    honest r e a (grid r x) = r.sym (a (position e x)) := by
  simp [honest,select]

/-- Extracting an honestly encoded label recovers the record. -/
lemma correct (a : Record F) : recover r e (some (encode r e a)) = a := by
  funext s
  simp only [recover,read,label,Option.getD_some,encode]
  rw [agrees,recover_position]
  exact Function.leftInverse_invFun r.sym.injective _

omit [Algebra (ZMod 2) F] [CharP F 2] in
/-- All decoder outcomes have individual degree at most 459. -/
lemma individual (l : Wide.Outcome F) : Individual 459 (read l) := by
  intro i z
  let x := Function.update z i 0
  let d : Wide.V F := Pi.single i 1
  have h (t : F) : Wide.shift x d t = Function.update z i t := by
    funext j
    by_cases e : j = i
    · subst j
      simp [x,d,Wide.shift]
    simp [x,d,Wide.shift,e]
  simp_rw [← h]
  exact (label l).prop d x

end

/-! The comparison bits and type-specific legality checks (sec:intermediate). -/
section

/-- Two comparison coordinates and a separate legality coordinate for each player. -/
abbrev Index := Fin 2 ⊕ Bool
/-- Random grid selector point and linear weights on the comparison rows. -/
abbrev Weight (F : Type) := Wide.V F × (Index → F)
variable (r : Root F) (e : Frame F)
local notation "Pts" => (Draw.uniform (Wide.V F))
variable (c : Check) (d : Bool) (p : Pair F)

/-- Comparison bits and the legality test assigned to this side. -/
def terms (z : Wide.V F) (y : F) : Index → F
  | .inl i => summary r e c d i p z y
  | .inr i => if i = d then phi y else 0

/-- Multiply a random linear combination of the terms by the grid selector. -/
def payload (w : Weight F) (z : Wide.V F) (y : F) :=
  mark w.1 z * ∑ i, w.2 i * terms r e c d p z y i

variable (z : F → Wide.V F) (h : ∀ i, Degree 1 (fun t => z t i))

include h in
/-- The comparison table has degree at most 56 along affine paths. -/
lemma tab_degree (i : Fin 2) (a : Fin 4) :
    Degree 56 (fun t => tab r e c d i p (z t) a) := by
  unfold tab
  refine Degree.sum (n:=56) (v:=fun u t => flags r e p.1 (z t) u *
    ∑ v, flags r e p.2 (z t) v * ↑₂ (c.bit d i u v a)) fun u => ?_
  refine (flags_degree r e z h _ _).mul (m:=28) ?_
  exact Degree.sum (v:=fun v t => flags r e p.2 (z t) v * ↑₂ (c.bit d i u v a))
    (fun v => (flags_degree r e z h _ v).mul (Degree.const 0 _))

variable {n : ℕ} {y : F → F} (g : Degree n y)

include g h in
/-- Allow for the cubic answer selector in the summary degree. -/
lemma summary_degree (i : Fin 2) :
    Degree (56+3*n) (fun t => summary r e c d i p (z t) (y t)) := by
  refine Degree.sum (v:=fun a t => tab r e c d i p (z t) a * (1+(y t+r.sym a)^3)) fun a => ?_
  exact (tab_degree r e c d p z h i a).mul ((Degree.const _ 1).add
    ((g.add (Degree.const n _)).pow 3))

include g h in
/-- Combine the summary and legality degree bounds. -/
theorem terms_degree (i : Index) :
    Degree (max (56+3*n) (4*n)) (fun t => terms r e c d p (z t) (y t) i) := by
  rcases i with i|i
  · exact (summary_degree r e c d p z h g i).mono (le_max_left _ _)
  by_cases k : i = d
  · simp only [terms,if_pos k,phi]
    exact ((g.pow 4).add (g.mono (by omega))).mono (le_max_right _ _)
  simp only [terms,if_neg k]
  exact Degree.const _ _

end

/-! Honest 68, arbitrary individual 1839 and line 2295 (sec:intermediate). -/
section
variable (r : Root F) (e : Frame F)
local notation "Pts" => (Draw.uniform (Wide.V F))

variable (c : Check) (d : Bool) (p : Pair F)

section
variable (w : Weight F)

/-- Payload after evaluating the selected label on the current point. -/
def polyH (l : Wide.Outcome F) (z : Wide.V F) :=
  payload r e c d p w z (read l z)

/-- Bound the payload degree from the path and label bounds. -/
lemma along {n m : ℕ} {l : Wide.Outcome F} {z : F → Wide.V F}
    (h : ∀ i, Degree 1 (fun t => z t i))
    (g : Degree n (fun t => read l (z t))) (k : Degree m (fun t => mark w.1 (z t))) :
    Degree (m + max (56+3*n) (4*n)) (fun t => polyH r e c d p w l (z t)) := by
  refine k.mul (Degree.sum (v:=fun i t => w.2 i * terms r e c d p (z t) (read l (z t)) i)
    fun i => scale _ ?_)
  exact terms_degree r e c d p z h g i

/-- Honest payloads have individual degree at most 68. -/
theorem small (a : Record F) : Individual 68 (polyH r e c d p w (some (encode r e a))) := by
  intro j z
  refine along r e c d p w (z:=fun t => Function.update z j t) (n:=3) (m:=3)
    (smUpdate z j) ?_ (mark_small _ j z)
  simp only [read,label,Option.getD_some,encode]
  exact honest_ind r e a j z

/-- Arbitrary decoded payloads have individual degree at most 1839. -/
theorem axis (l : Wide.Outcome F) : Individual 1839 (polyH r e c d p w l) := by
  intro j z
  exact along r e c d p w (z:=fun t => Function.update z j t)
    (smUpdate z j) (individual l j z) (mark_small _ j z)

/-- Arbitrary decoded payloads have line degree at most 2295. -/
theorem line (l : Wide.Outcome F) (x u : Wide.V F) :
    Degree 2295 (fun t => polyH r e c d p w l (Wide.shift x u t)) := by
  have h (i) : Degree 1 (fun t : F => Wide.shift x u t i) := by
    simp only [Wide.shift,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact (Degree.const 1 _).add (Wide.linear _)
  exact along r e c d p w (z:=Wide.shift x u) (l:=l) (n:=459)
    h ((label l).prop u x) (mark_path _ _ h)

end

/-! Every lost position is seen by a comparison bit or a legality row (sec:intermediate). -/

/-- Comparison and legality row at an embedded grid point. -/
def row (l : Wide.Outcome F) (x : Cells) :=
  terms r e c d p (grid r x) (read l (grid r x))

variable (q : Fintype.card F = 2^18) [DecidableEq F]
include q

/-- Winning honest records give equal rows on the grid. -/
theorem perfect_row {a b : Record F} (h : (original e).V p.1 p.2 a b = true) (x : Cells) :
    row r e c false p (some (encode r e a)) x =
    row r e c true p (some (encode r e b)) x := by
  have k := (c.win ..).mp ((accepts e _ _ _ _).mp h (position e x))
  funext i
  simp only [row,read,label,Option.getD_some,encode,agrees]
  rcases i with i|i
  · simp only [terms,summary_exact r e c q,k i]
  · simp only [terms,(r.legal _).mpr (show ∃ j, r.sym j = r.sym (a (position e x)) from
      ⟨_,rfl⟩),(r.legal _).mpr (show ∃ j, r.sym j = r.sym (b (position e x)) from
      ⟨_,rfl⟩),ite_self]

omit q [DecidableEq F] [Fintype F] in
/-- A legal readout agrees with the encoding of its extracted symbol. -/
lemma legal_read (a : Wide.Outcome F) (s : Seed.Domain F)
    (h : phi (read a (grid r (cellOf e s))) = 0) :
    read a (grid r (cellOf e s)) = r.sym (recover r e a s) := by
  obtain ⟨i,k⟩ := (r.legal _).mp h
  rw [recover,← k,Function.leftInverse_invFun r.sym.injective i]

/-- A losing pair of extracted records forces a differing comparison row. -/
theorem witness {a b : Wide.Outcome F}
    (h : (original e).V p.1 p.2 (recover r e a) (recover r e b) ≠ true) :
    ∃ x, row r e c false p a x ≠ row r e c true p b x := by
  by_contra! k
  refine h ((accepts e _ _ _ _).mpr fun s => (c.win ..).mpr fun i => ?_)
  have j := k (cellOf e s)
  have l := congrFun j (.inr false)
  have t := congrFun j (.inr true)
  simp only [row,terms,if_true,Bool.false_eq_true,Bool.true_eq_false,if_false] at l t
  have w := congrFun j (.inl i)
  simp only [row,terms,legal_read r e a s l,legal_read r e b s t.symm,
    summary_exact r e c q,recover_position] at w
  exact (algebraMap Bit F).injective w

end

/-! Uniform field functionals for the weights and prefix hash (sec:intermediate). -/
section
variable {I : Type} [Fintype I] [DecidableEq I]

omit [CharP F 2] [Algebra (ZMod 2) F]

/-- A random linear functional is uniform on a nonzero vector. -/
lemma linear_uniform {v : I → F} (h : v ≠ 0) (u : F → ℝ) :
    (Draw.uniform (I → F)).E (fun a => u (Power.linear a v)) = (Par).E u := by
  refine Lists.push (fun a => Power.linear a v) ?_ ?_ u
  · intro a b
    simp only [Power.linear,Pi.add_apply,add_mul,sum_add_distrib]
  obtain ⟨i,h⟩ := Function.ne_iff.mp h
  change v i ≠ 0 at h
  intro y
  refine ⟨fun j => if j = i then y/v i else 0,?_⟩
  simp only [Power.linear,ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true,div_mul_cancel₀ _ h]

/-- Compute the chance that a random linear functional hits a fixed target. -/
lemma linear_hit (q : Fintype.card F = 2^18) {v : I → F} (h : v ≠ 0) :
    (Draw.uniform (I → F)).E (fun a => if Power.linear a v = 0 then 1 else 0) = 1/262144 := by
  rw [linear_uniform h (fun y => if y = 0 then 1 else 0)]
  simp [Draw.E,Draw.uniform,q]

/-- Distinct vectors collide under a random linear functional with probability one over the field
size. -/
lemma linear_collision (q : Fintype.card F = 2^18) {v w : I → F} (h : v ≠ w) :
    (Draw.uniform (I → F)).E (fun a => if Power.linear a v = Power.linear a w then 1 else 0) =
    1/262144 := by
  have k := linear_hit q (sub_ne_zero.mpr h)
  simpa only [Power.linear,Pi.sub_apply,mul_sub,sum_sub_distrib,sub_eq_zero] using k

/-- Bound the fraction of roots of a nonzero function of bounded degree. -/
lemma zero_bound {n : ℕ} (q : Fintype.card F = 2^18) {f : F → F}
    (h : Degree n f) {a : F} (k : f a ≠ 0) :
    (Par).E (fun t => if f t = 0 then 1 else 0) ≤ n/262144 := by
  obtain ⟨p,b,r⟩ := h
  have i : p ≠ 0 := by
    intro i
    rw [← r,i,Polynomial.eval_zero] at k
    contradiction
  simp only [Draw.E,Draw.uniform,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [q,show ((↑(2^18:ℕ)):ℝ) = 262144 by norm_num,div_eq_inv_mul]
  have z := Wire.root_set i b
  simp only [r] at z
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast z) (by positivity)

end

/-! Evaluate the grid kernel on random lines from a known discrepancy. -/
section
local notation "Pts" => (Draw.uniform (Wide.V F))

omit [CharP F 2] [Algebra (ZMod 2) F]
variable (q : Fintype.card F = 2^18)
include q

/-- From a known nonzero value bound the zero fraction by sampling lines (sec:intermediate). -/
theorem find_zero (u : Wide.V F) (f : Wide.V F → F)
    (h : ∀ d, Degree 459 (fun t => f (Wide.shift u d t))) (k : f u ≠ 0) :
    (Pts).E (fun z => if f z = 0 then 1 else 0) ≤ 459/262143 := by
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

variable (G : (Index → F) → Wide.V F → F)
local notation "Ks" => (Draw.uniform (Index → F))

/-- Combine the random linear and polynomial tests for a discrepancy (sec:intermediate). -/
lemma double_test (x : Wide.V F) (h : ∀ a d, Degree 459 (fun t => G a (Wide.shift x d t)))
    (k : (Ks).E (fun a => if G a x = 0 then 1 else 0) = 1/262144) :
    (Ks).E (fun a => (Pts).E (fun z => if G a z = 0 then 1 else 0)) ≤ 460/262144 := by
  have m (a) : (Pts).E (fun z => if G a z = 0 then 1 else 0) ≤
      459/262143 + (1-459/262143)*(if G a x = 0 then 1 else 0) := by
    by_cases e : G a x = 0
    · rw [if_pos e,mul_one,add_sub_cancel]
      exact ((Pts).mono (g:=fun _ => 1) (fun _ => by split <;> norm_num)).trans (Draw.const ..).le
    rw [if_neg e,mul_zero,add_zero]
    exact find_zero q x (G a) (h a) e
  have l := (Ks).mono m
  rw [Draw.add,Draw.const,Draw.scale,k] at l
  exact l.trans (by norm_num)

end

/-! Uniform discrepancy bound on the initial sums (sec:intermediate). -/
variable (r : Root F) (e : Frame F)
local notation "Pts" => (Draw.uniform (Wide.V F))

variable (c : Check) (d : Bool) (p : Pair F)

/-- Sum the weighted payload over the entire grid. -/
def total (l : Wide.Outcome F) (w : Weight F) :=
  ∑ x, polyH r e c d p w l (grid r x)

/-- A selector point on the grid reads exactly one weighted row. -/
lemma at_grid (l : Wide.Outcome F) (a : Index → F) (x : Cells) :
    total r e c d p l (grid r x,a) = Power.linear a (row r e c d p l x) := by
  simp [total,polyH,payload,select,row,Power.linear]

/-- The grid sum has degree at most 459 in the affine selector path. -/
lemma total_degree (l : Wide.Outcome F) (a : Index → F) (u v : Wide.V F) :
    Degree 459 (fun t => total r e c d p l (Wide.shift u v t,a)) := by
  have h (j) : Degree 1 (fun t : F => Wide.shift u v t j) := by
    simp only [Wide.shift,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact (Degree.const 1 _).add (Wide.linear _)
  refine Degree.sum (v:=fun x t => polyH r e c d p (Wide.shift u v t,a) l (grid r x))
    fun x => ?_
  simp only [polyH,payload,symm (Wide.shift u v _)]
  exact (mark_path _ _ h).mul (Degree.const 0 _)

variable (q : Fintype.card F = 2^18) [DecidableEq F]
include q

/-- A losing pair of records gives equal grid sums only with small probability. -/
theorem separate {a b : Wide.Outcome F}
    (h : (original e).V p.1 p.2 (recover r e a) (recover r e b) ≠ true) :
    (Draw.uniform (Weight F)).E (fun w =>
      if total r e c false p a w = total r e c true p b w then 1 else 0) ≤ 460/262144 := by
  obtain ⟨x,k⟩ := witness r e c p q h
  rw [uniform_prod,Draw.flip]
  let G (j : Index → F) (u : Wide.V F) :=
    total r e c false p a (u,j) - total r e c true p b (u,j)
  have m (j : Index → F) (v : Wide.V F) :
      Degree 459 (fun t => G j (Wide.shift (grid r x) v t)) := by
    simp only [G,show ∀ x y : F, x-y=x+(-1)*y by intro x y; ring]
    exact (total_degree r e c false p _ _ _ _).add (scale _ (total_degree r e c true p _ _ _ _))
  have l := double_test q G (grid r x) m (by
    simp only [G,sub_eq_zero,at_grid]
    refine Eq.trans ?_ (linear_collision q k)
    refine Draw.cong _ fun j => ?_
    split <;> simp_all only)
  simpa only [G,sub_eq_zero] using l

/-- Winning honest records give equal sums for every choice of weights. -/
theorem same {a b : Record F} (h : (original e).V p.1 p.2 a b = true) (w : Weight F) :
    total r e c false p (some (encode r e a)) w = total r e c true p (some (encode r e b)) w := by
  refine sum_congr rfl fun x _ => ?_
  change mark w.1 (grid r x) * Power.linear w.2 (row r e c false p (some (encode r e a)) x) =
    mark w.1 (grid r x) * Power.linear w.2 (row r e c true p (some (encode r e b)) x)
  rw [perfect_row r e c p q h x]

end MIPStar.GapFormal.ScalePrice.First
