import Connes.GapFormal.RimNumber

/-! costincidence.tex. A dense pool of choices at every stage (sec:incidence). -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Incidence
open Finset Signal Wire
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

section
variable {n : ℕ}

/-- Candidates avoiding excessive overlap with all earlier choices. -/
def usable (I : Fin n → Places) := pool \ univ.biUnion (fun j => heavy (I j))

/-- Each usable candidate meets every previous set in at most 29 positions. -/
lemma legal {I : Fin n → Places} {s : Places} :
    s ∈ usable I ↔ s ∈ pool ∧ ∀ j, (I j ∩ s).card ≤ 29 := by
  simp only [usable,mem_sdiff,mem_biUnion,mem_univ,true_and,heavy,mem_filter]
  constructor
  · exact fun h => ⟨h.1,fun i => le_of_not_gt fun k => h.2 ⟨i,h.1,k⟩⟩
  · exact fun h => ⟨h.1,fun ⟨i,_,k⟩ => (h.2 i).not_gt k⟩

/-- Remove at most one part in 200 from the pool. -/
private lemma size' {a b c d : ℕ} (h : 200*b ≤ a) (k : c+d=a) (w : d ≤ b) :
    199*a ≤ 200*c := by omega

/-- Convert the full incidence count into a bound relative to the surviving pool. -/
private lemma mass' {a b c d : ℕ} (h : c ≤ b) (k : 296*b = 54*a) (w : 199*a ≤ 200*d) :
    199*296*c ≤ 200*54*d := by omega

/-- At least 199 out of every 200 candidates remain available. -/
lemma size {I : Fin n → Places} (hn : n ≤ 476237004) (h : ∀ j, I j ∈ pool) :
    199*pool.card ≤ 200*(usable I).card := by
  have p : 200*(univ.biUnion (fun j => heavy (I j))).card ≤ pool.card := by
    refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 476237004)
    rw [← mul_assoc,mul_sum]
    refine le_trans (b:=∑ _i : Fin n, pool.card) (sum_le_sum fun i _ => ?_) ?_
    · rw [Nat.mul_comm 476237004]
      exact excluded (h i)
    · rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
      exact Nat.mul_le_mul_right _ hn
  have k := card_sdiff_add_card_inter pool (univ.biUnion fun j => heavy (I j))
  have w := card_le_card (inter_subset_right (s₁:=pool)
    (s₂:=univ.biUnion fun j => heavy (I j)))
  exact size' p k w

/-- Upper bound on the conditional inclusion probability in any usable pool. -/
def p : ℝ := (200*54)/(199*296)

/-- Bound the excess inclusion count of each label in a dense subpool. -/
lemma mass (S : Finset Places) (h : S ⊆ pool) (d : 199*pool.card ≤ 200*S.card)
    (i : Label) : (∑ t ∈ S, ((if i ∈ t then 1 else 0:ℝ)-p)) ≤ 0 := by
  rw [sum_sub_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one]
  have hi := card_le_card (filter_subset_filter (fun t => i ∈ t) h)
  have k := marginal i
  have r : 199*296*(S.filter (fun t => i ∈ t)).card ≤ 200*54*S.card := mass' hi k d
  have y : 199*296*((S.filter (fun t => i ∈ t)).card:ℝ) ≤ 200*54*S.card := by exact_mod_cast r
  unfold p
  linarith only [y]

end

/-! Choose the next set by deterministic averaging (sec:incidence). -/

/-- Squared positive excess of a label's usage. -/
def energy (x : ℝ) : ℝ := (max x 0)^2

/-- Bound the energy after one increment of size at most one. -/
lemma energy_le (x r : ℝ) (a : -1 ≤ r) (b : r ≤ 1) :
    energy (x+r) ≤ energy x + 2 * max x 0 * r + 1 := by
  unfold energy
  have h : max (x+r) 0 ≤ max x 0 + r ∨ max (x+r) 0 = 0 := by
    rcases le_total (x+r) 0 with z|z
    · exact Or.inr (max_eq_right z)
    · rw [max_eq_left z]
      exact Or.inl (add_le_add_left (le_max_left _ _) _)
  have k := mul_nonneg (by linarith : 0 ≤ 1+r) (by linarith : 0 ≤ 1-r)
  rcases h with h|h
  · nlinarith only [k,pow_le_pow_left₀ (le_max_right _ _) h 2]
  · rw [h]
    nlinarith only [k,sq_nonneg (max x 0+r)]

/-- Indicator that a candidate contains the chosen label. -/
def hit (i : Label) (t : Places) : ℝ := if i ∈ t then 1 else 0

/-- Average the energy increment for one label over the remaining candidates. -/
lemma one_slot (S : Finset Places) (h : S ⊆ pool) (d : 199*pool.card ≤ 200*S.card)
    (i : Label) (x : ℝ) : (∑ t ∈ S, energy (x+(hit i t-p))) ≤
      ∑ _t ∈ S, (energy x+1) := by
  calc
    _ ≤ ∑ t ∈ S, (energy x+1 + (2 * max x 0)*(hit i t-p)) := by
      refine sum_le_sum fun t _ => ?_
      rw [add_right_comm (energy x)]
      apply energy_le <;> unfold hit p <;> split <;> norm_num
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum]
      exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (by norm_num) (le_max_right _ _)) (mass S h d i))

/-- Choose a candidate adding at most 296 to the total energy. -/
lemma select (S : Finset Places) (h : S ⊆ pool) (d : 199*pool.card ≤ 200*S.card)
    (x : Label → ℝ) :
    ∃ t ∈ S, ∑ i, energy (x i+(hit i t-p)) ≤ (∑ i, energy (x i)) + 296 := by
  have k := positive
  refine exists_le_of_sum_le (card_pos.mp (Nat.pos_of_mul_pos_left (show 0 < 200*S.card from
    lt_of_lt_of_le (Nat.mul_pos (by decide) k) d) : 0 < S.card)) ?_
  rw [sum_comm]
  refine (sum_le_sum fun i _ => one_slot S h d i (x i)).trans_eq ?_
  rw [sum_comm]
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,Nat.cast_ofNat]

/-! costpacked.tex. An assignment of the 54-slot subsets (sec:packed). -/
section
variable {n : ℕ}

/-- Pairwise intersection bound for a sequence of slot sets. -/
def Separated (I : Fin n → Places) : Prop :=
  ∀ i j, i ≠ j → (I i ∩ I j).card ≤ 29

/-- Excess usage count of a label over the chosen linear allowance. -/
def load (I : Fin n → Places) (i : Label) := (∑ j, hit i (I j)) - n*p

/-- Construct separated sets while controlling the total squared positive excess. -/
lemma construct (n : ℕ) (hn : n ≤ 476237004) :
    ∃ I : Fin n → Places, (∀ j, I j ∈ pool) ∧ Separated I ∧
      ∑ i, energy (load I i) ≤ (n:ℝ)*296 := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0,fun j => Fin.elim0 j,fun j => Fin.elim0 j,?_⟩
    simp [load,energy]
  | succ n ih =>
    obtain ⟨I,hI,hk,h⟩ := ih (by omega)
    obtain ⟨s,hs,b⟩ := select (usable I) sdiff_subset (size (by omega) hI) (load I)
    obtain ⟨hs,hj⟩ := legal.mp hs
    let J : Fin (n+1) → Places := Fin.cons s I
    refine ⟨J,?_,?_,?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => exact hs
      | succ j => simpa only [J,Fin.cons_succ] using hI j
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp only [J,Fin.cons_zero,Fin.cons_succ,ne_eq,Fin.succ_inj]
      · exact fun a => (a trivial).elim
      · exact fun _ => by rw [inter_comm]; exact hj _
      · exact fun _ => hj _
      · exact hk _ _
    · have a (i : Label) : load J i = load I i+(hit i s-p) := by
        rw [load,Fin.sum_univ_succ,load,Nat.cast_succ]
        simp only [J,Fin.cons_zero,Fin.cons_succ]
        ring
      simp only [a,Nat.cast_succ]
      linarith only [h,b]

end

/-! Incidence choice with the advertised occupancy and overlap (sec:packed). -/
section

/-- The coordinates used in one slot of the third row. -/
def active (I : Index → Places) (t : Label) : Finset Index := univ.filter (fun j => t ∈ I j)

/-- All combinatorial conditions imposed on the choice of incidence sets. -/
structure Chart where
  slots : Index → Places
  card : ∀ j, (slots j).card = 54
  overlap : Separated slots
  bound : ∀ t, (active slots t).card ≤ 87765811

/-- The potential bound implies the integer occupancy cap of 87,765,811. -/
private lemma bound {a : ℕ}
    (h : energy ((a:ℝ)-476237004*p) ≤ 476237004*296) : a ≤ 87765811 := by
  by_contra! hn
  have g : (87765812:ℝ) ≤ a := by exact_mod_cast Nat.succ_le_of_lt hn
  have k : (87765812:ℝ)-476237004*p ≤ max ((a:ℝ)-476237004*p) 0 :=
    (sub_le_sub_right g _).trans (le_max_left _ _)
  have v := (pow_le_pow_left₀ (by norm_num [p]) k 2).trans h
  norm_num [p] at v

/-- Existence requires no hypothesis on the field. -/
theorem available : Nonempty Chart := by
  obtain ⟨I,m,s,l⟩ := construct 476237004 le_rfl
  refine ⟨I,fun j => (mem_pool _).mp (m j),s,fun i => bound ?_⟩
  have x := (single_le_sum (f:=fun i => energy (load I i)) (fun _ _ => sq_nonneg _)
    (mem_univ i)).trans l
  simp only [load,hit,← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_ofNat] at x
  exact x

namespace Chart
variable (C : Chart)

/-- Enumerate the 54 chosen labels of an index. -/
def order (j : Index) : Diag ≃ ↥(C.slots j) :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,C.card])).symm

/-- Label assigned to a given diagonal position. -/
def slot (j : Index) (i : Diag) : Label := C.order j i

/-- The chosen label activates its original index. -/
lemma belongs (j : Index) (i : Diag) : j ∈ active C.slots (C.slot j i) :=
  mem_filter.mpr ⟨mem_univ _,(C.order j i).property⟩

/-- Sum over the diagonal by summing over the chosen label set. -/
lemma visit (j : Index) (f : Label → ℝ) :
    ∑ i, f (C.slot j i) = ∑ t ∈ C.slots j, f t := by
  rw [← sum_coe_sort (C.slots j) f]
  exact (C.order j).sum_comp (fun t => f t.val)

end Chart

end

/-! Finite union bound and independent nonidentical coordinate tests (sec:packed). -/
section
variable {I A : Type} [Fintype A] [Nonempty A]
local notation "U" => Draw.uniform

/-- Indicator of an event as a real number. -/
def flag (p : Prop) : ℝ := if p then 1 else 0

/-- An event that holds has indicator one. -/
lemma yes {p : Prop} (h : p) : flag p = 1 := if_pos h
/-- A false event has indicator zero. -/
lemma no {p : Prop} (h : ¬p) : flag p = 0 := if_neg h
/-- An indicator is nonnegative. -/
lemma nn (p : Prop) : 0 ≤ flag p := by unfold flag; split <;> norm_num

/-- Bound a union of events by the number of indices times a common rate. -/
lemma union (s : Finset I) (a : A → Prop) (b : I → A → Prop)
    (h : ∀ x, a x → ∃ i ∈ s, b i x) {z : ℝ}
    (g : ∀ i ∈ s, (U A).E (fun x => flag (b i x)) ≤ z) :
    (U A).E (fun x => flag (a x)) ≤ s.card*z := by
  calc
    _ ≤ (U A).E (fun x => ∑ i ∈ s, flag (b i x)) := by
      refine Draw.mono _ fun x => ?_
      by_cases e : a x
      · obtain ⟨i,hi,v⟩ := h x e
        exact (show flag (a x) = flag (b i x) by rw [yes e,yes v]).le.trans
          (single_le_sum (f:=fun i => flag (b i x)) (fun _ _ => nn _) hi)
      · rw [no e]
        exact sum_nonneg fun _ _ => nn _
    _ ≤ _ := by
      unfold Draw.E at g ⊢
      simp only [mul_sum]
      rw [sum_comm]
      exact (sum_le_sum g).trans_eq (by rw [sum_const,nsmul_eq_mul])

/-- Two events of total probability below one can both be avoided. -/
lemma avoid_both (a b : A → Prop)
    (h : (U A).E (fun x => flag (a x)) + (U A).E (fun x => flag (b x)) < 1) :
    ∃ x, ¬a x ∧ ¬b x := by
  by_contra! hn
  apply h.not_ge
  rw [← Draw.add]
  conv_lhs => rw [← (U A).const 1]
  refine Draw.mono _ fun x => ?_
  by_cases he : a x
  · rw [yes he]; exact le_add_of_nonneg_right (nn _)
  · rw [no he,yes (hn x he),zero_add]

variable [Fintype I] [DecidableEq I]

/-- Independent uniform coordinates factor the expectation of a product. -/
lemma independent (f : I → A → ℝ) :
    (U (I → A)).E (fun z => ∏ i, f i (z i)) = ∏ i, (U A).E (f i) := by
  simp only [Draw.E,Draw.uniform,← Finset.mul_sum,Fintype.prod_sum,Fintype.card_fun,
    Nat.cast_pow,← inv_pow,prod_mul_distrib,prod_const,card_univ]

/-- Compute the probability that every coordinate passes its own test. -/
lemma all (b : I → A → Prop) :
    (U (I → A)).E (fun z => flag (∀ i, b i (z i))) =
    ∏ i, (U A).E (fun a => flag (b i a)) := by
  rw [← independent (fun i a => flag (b i a))]
  refine Draw.cong _ fun z => ?_
  by_cases h : ∀ i, b i (z i)
  · rw [yes h,prod_eq_one (fun i _ => yes (h i))]
  · rw [no h]
    obtain ⟨i,h⟩ := not_forall.mp h
    exact (prod_eq_zero (mem_univ i) (no h)).symm

end

/-! Uniform sums and dependence on a prescribed set (sec:packed). -/
open Module

variable {F V : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V]
local notation "U" => Draw.uniform

section

/-- Uniform sampling gives the reciprocal alphabet size at a specified outcome. -/
lemma zero_mass {A B : Type} [AddCommGroup A] [Fintype A] [AddCommGroup B] [Fintype B]
    (f : A → B) (h : ∀ x y, f (x+y) = f x+f y) (k : Function.Surjective f) :
    (U A).E (fun x => flag (f x = 0)) = (Fintype.card B:ℝ)⁻¹ := by
  rw [Lists.push f h k (fun b => flag (b = 0))]
  simp [Draw.E,Draw.uniform,flag]

variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype F] in
/-- A nontrivial linear combination of uniform vectors is uniform at zero. -/
lemma uniform_sum (s : Finset I) (a : ↥s → F) (h : a ≠ 0) :
    (U (I → V)).E (fun w => flag ((∑ i : ↥s, a i • w i) = 0)) = (Fintype.card V:ℝ)⁻¹ := by
  refine zero_mass (fun w : I → V => ∑ i : ↥s, a i • w i) ?_ ?_
  · intro x y
    simp only [Pi.add_apply,smul_add,sum_add_distrib]
  · obtain ⟨j,hj⟩ : ∃ j, a j ≠ 0 := Function.ne_iff.mp h
    intro v
    refine ⟨fun k => if k = j.val then (a j)⁻¹ • v else 0,?_⟩
    dsimp only
    rw [sum_eq_single j]
    · simp [hj]
    · exact fun i _ hi => by rw [if_neg (fun he => hi (Subtype.ext he)),smul_zero]
    · simp

/-- Linear dependence of the sampled vectors on an index set. -/
def dep (F : Type) [Field F] [Module F V] (s : Finset I) (w : I → V) :=
  ¬ LinearIndependent F (fun i : ↥s => w i)

/-- Union bound the chance of dependence on a fixed index set. -/
lemma singular (F : Type) [Field F] [Fintype F] [Module F V] (s : Finset I) :
    (U (I → V)).E (fun w => flag (dep F s w)) ≤
      (Fintype.card F:ℝ)^s.card*(Fintype.card V:ℝ)⁻¹ := by
  have k : (Fintype.card F:ℝ)^s.card = ↑(univ : Finset (↥s → F)).card := by
    rw [card_univ,Fintype.card_fun,Fintype.card_coe,Nat.cast_pow]
  rw [k]
  apply union univ (dep F s)
    (fun a w => a ≠ 0 ∧ ∑ i : ↥s, a i • w i = 0)
  · intro w h
    rw [dep,Fintype.linearIndependent_iff] at h
    push Not at h
    obtain ⟨a,ha,i,hi⟩ := h
    exact ⟨a,mem_univ _,fun he => hi (congrFun he i),ha⟩
  · intro a _
    by_cases h : a = 0
    · simp only [h,ne_eq,not_true_eq_false,false_and,no not_false,Draw.const]
      positivity
    · simp only [and_iff_right h]
      exact (uniform_sum s a h).le

end

/-! A nonzero dual coordinate vanishes on few vector samples (sec:packed). -/
section
variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype F] [Fintype V] in
/-- A nonzero linear functional onto the field is surjective. -/
lemma onto {x : Dual F V} (h : x ≠ 0) : Function.Surjective x := by
  obtain ⟨v,hv⟩ : ∃ v, x v ≠ 0 := by
    by_contra! hv
    exact h (LinearMap.ext hv)
  exact fun a => ⟨(a / x v) • v,by rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hv]⟩

/-- Compute the probability of vanishing on all samples in a chosen subset. -/
lemma vanishes (s : Finset I) {x : Dual F V} (h : x ≠ 0) :
    (U (I → V)).E (fun w => flag (∀ i, i ∈ s → x (w i) = 0)) =
    ((Fintype.card F:ℝ)⁻¹)^s.card := by
  have t (i : I) : (U V).E (fun v => flag (i ∈ s → x v = 0)) =
      if i ∈ s then (Fintype.card F:ℝ)⁻¹ else 1 := by
    by_cases hi : i ∈ s
    · simp only [hi,true_implies,ite_true]
      exact zero_mass x (map_add x) (onto h)
    · simp only [hi,false_implies,yes trivial,Draw.const,ite_false]
  rw [all (fun i v => i ∈ s → x v = 0)]
  simp only [t,← prod_filter,prod_const,filter_mem_eq_inter,univ_inter]

/-- Indices where the sampled vector lies in the kernel. -/
def zeros (x : Dual F V) (w : I → V) := univ.filter fun i => x (w i) = 0

/-- Bound the probability of at least the specified number of kernel hits. -/
lemma too_many (n : ℕ) {x : Dual F V} (h : x ≠ 0) :
    (U (I → V)).E (fun w => flag (n < (zeros x w).card)) ≤
      2^Fintype.card I*((Fintype.card F:ℝ)⁻¹)^n := by
  have k : (2:ℝ)^Fintype.card I = ↑(univ : Finset (Finset I)).card := by
    rw [card_univ,Fintype.card_finset,Nat.cast_pow,Nat.cast_ofNat]
  rw [k]
  apply union univ _ (fun s w => n < s.card ∧ ∀ i, i ∈ s → x (w i) = 0)
  · exact fun w e => ⟨zeros x w,mem_univ _,e,fun _ k => (mem_filter.mp k).2⟩
  · intro s _
    by_cases e : n < s.card
    · simp only [and_iff_right e]
      rw [vanishes s h]
      have b : (1:ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos (α:=F)
      exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ b) e.le
    · simp only [e,false_and,no not_false,Draw.const]
      positivity

end

/-! Both union bounds by comparing exponents symbolically. -/
variable (q : Fintype.card F = 2^18) (m : Fintype.card V = Fintype.card F^176947200)

section

include q m
omit [Field F] [AddCommGroup V] [Module F V] in
/-- Verify the union bound for simultaneous independence by comparing powers (sec:packed). -/
lemma independence_fee :
    (296*296:ℝ)*((Fintype.card F:ℝ)^175531622*(Fintype.card V:ℝ)⁻¹) ≤ 1/16 := by
  have u : (Fintype.card F:ℝ) = 2^18 := by exact_mod_cast q
  rw [m,Nat.cast_pow,u,← pow_mul,← pow_mul,← mul_assoc,← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_right_comm]
  refine (mul_le_mul_of_nonneg_right
    (by norm_num : (296*296:ℝ)*16 ≤ 2^21) (by positivity)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by decide)

omit [Field F] [AddCommGroup V] [Module F V] in
/-- Verify the union bound on all nonzero dual frequencies by comparing powers (sec:packed). -/
lemma frequency_fee :
    (Fintype.card V:ℝ)*(2^476237004*((Fintype.card F:ℝ)⁻¹)^204781911) ≤ 1/16 := by
  have u : (Fintype.card F:ℝ) = 2^18 := by exact_mod_cast q
  rw [m,Nat.cast_pow,u,inv_pow,← pow_mul,← pow_mul,← mul_assoc,← pow_add,
    ← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num),one_mul,
    show (16:ℝ)=2^4 by norm_num,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by decide)

end

/-! A simultaneous family of vectors for every slot (sec:packed). -/
variable (C : Chart)

/-- The field-vector conditions, including independence within a slot. -/
structure Vectors (F V : Type) [Field F] [AddCommGroup V] [Module F V] (C : Chart) where
  w : Index → V
  free : ∀ s t, LinearIndependent F (fun j : ↥(active C.slots s ∪ active C.slots t) => w j)
  small : ∀ x : Dual F V, x ≠ 0 → (zeros x w).card ≤ 204781911

omit [Field F] [Fintype F] [Module F V] [Fintype V] [AddCommGroup V] in
/-- Place a witnessing pair in the full finite product. -/
private lemma product_mem {A : Type} [Fintype A] {P : A → A → Prop}
    (h : ∃ s t, P s t) : ∃ y ∈ (univ : Finset (A × A)), P y.1 y.2 := by
  obtain ⟨s,t,k⟩ := h
  exact ⟨(s,t),mem_univ _,k⟩

include m q

/-- Bound the chance of dependence on any required union of active sets. -/
lemma free_prob :
    (U (Index → V)).E (fun w => flag (∃ s t, dep F
      (active C.slots s ∪ active C.slots t) w)) ≤ 1/16 := by
  refine le_trans ?_ (independence_fee q m)
  have k : (296*296:ℝ) = ↑(univ : Finset (Label × Label)).card := by
    rw [card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
  rw [k]
  apply union univ _ (fun st => dep F (active C.slots st.1 ∪ active C.slots st.2))
  · intro w h
    exact product_mem (P:=fun s t => dep F (active C.slots s ∪ active C.slots t) w) h
  intro st _
  refine (singular F _).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have h : (1:ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos (α:=F)
  exact pow_le_pow_right₀ h ((card_union_le _ _).trans
    (Nat.add_le_add (C.bound _) (C.bound _)))

/-- Bound the chance of too many zeros for any nonzero functional. -/
lemma small_prob [Fintype (Dual F V)] :
    (U (Index → V)).E (fun w => flag (∃ x : Dual F V, x ≠ 0 ∧
      204781911 < (zeros x w).card)) ≤ 1/16 := by
  refine le_trans ?_ (frequency_fee q m)
  have k : (Fintype.card V:ℝ) = ↑(univ : Finset (Dual F V)).card :=
    by rw [card_univ,Connes.Dinur.BridgeFourier.dual_card]
  rw [k]
  apply union univ _ (fun x w => x ≠ 0 ∧ 204781911 < (zeros x w).card)
  · exact fun _ ⟨x,h⟩ => ⟨x,mem_univ _,h⟩
  intro x _
  by_cases h : x = 0
  · simp only [h,ne_eq,not_true_eq_false,false_and,no not_false,Draw.const]
    positivity
  · simp only [and_iff_right h]
    have e := too_many (I:=Index) 204781911 h
    rw [Fintype.card_fin] at e
    exact e

/-- Choose a vector family meeting the independence and frequency conditions. -/
theorem choose_vectors : Nonempty (Vectors F V C) := by
  letI := Connes.Dinur.BridgeFourier.dualEnum F V
  obtain ⟨w,h,k⟩ := avoid_both _ _ ((add_le_add (free_prob q m C) (small_prob q m)).trans_lt
    (by norm_num))
  exact ⟨w,fun s t => Classical.byContradiction fun e => h ⟨s,t,e⟩,
    fun x hx => le_of_not_gt fun e => k ⟨x,hx,e⟩⟩

end MIPStar.GapFormal.ScalePrice.Incidence
