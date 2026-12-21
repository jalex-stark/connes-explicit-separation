import Connes.GapFormal.PrismDelete
import Connes.GapFormal.RecordResult

/-! Dinur/paper/costreuse.tex. Scale weights by 208. The required
diagonal in each block is 32 times its number of deletions, so the
diagonal sum reduces to nine applications of pair uniqueness (sec:reuse). -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Prism
open Wire Signal Finset

section
set_option maxHeartbeats 300000

section
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
open scoped Classical

/-- Count deletions by summing incidences with the nine removed points. -/
lemma lost_sum (b : Block) : lost b = ∑ z ∈ dead, if z ∈ full b then 1 else 0 := by
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one,filter_mem_eq_inter]
  rfl

/-- Each scale and slot determines one translation through the specified residue.
Distinct slots give distinct blocks at the same scale. -/
lemma pencil_eq (z : P) : (∑ b, if z ∈ full b then 1 else 0 : ℕ) = 23832 := by
  let f : Cycle × Slot → Block := fun t => (t.1,z-unit^t.1.val*points t.2)
  have a (t) : entry (f t) t.2 = z := by simp [f,entry]
  have h : Function.Injective f := by
    intro i j e
    have k : entry (f i) j.2 = z := by rw [e]; exact a j
    have p : (f i).1 = (f j).1 := congrArg Prod.fst e
    exact Prod.ext p (inj (f i) ((a i).trans k.symm))
  have cover : univ.filter (fun b => z ∈ full b) = univ.image f := by
    ext b
    simp only [mem_filter,mem_image,Finset.mem_univ,true_and]
    constructor
    · intro hc
      obtain ⟨j,ej⟩ := (full_iff b z).mp hc
      refine ⟨(b.1,j),Prod.ext rfl ?_⟩
      change z - unit^b.1.val*points j = b.2
      exact sub_eq_of_eq_add ej.symm
    · rintro ⟨t,rfl⟩
      exact (full_iff (f t) z).mpr ⟨t.2,a t⟩
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one,cover,card_image_of_injective _ h,
    card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]

/-- At most 23,832 blocks contain a fixed residue. -/
lemma pencil (z : P) : (∑ b, if z ∈ full b then 1 else 0 : ℕ) ≤ 23832 :=
  (pencil_eq z).le

/-- Count every incidence with a deleted point once, including the nine
incidences in the original block. -/
theorem budget_eq : ∑ b, lost b = 214488 := by
  simp_rw [lost_sum]
  rw [sum_comm,sum_congr rfl (fun z _ => pencil_eq z),sum_const,dead_card,smul_eq_mul]

/-- The total number of incidences with deleted points is at most 214,488. -/
theorem budget : ∑ b, lost b ≤ 214488 := budget_eq.le

end

set_option maxRecDepth 512
set_option synthInstance.maxSize 4096
open scoped Classical

/-- Each distinct pair contributes the weight of its unique common block. -/
lemma twice {x y : P} (h : x ≠ y) (r : ℝ) :
    (∑ b, if x ∈ full b ∧ y ∈ full b then r else 0) = r := by
  obtain ⟨b,⟨u,v⟩,w⟩ := meet h
  rw [sum_eq_single b]
  · exact if_pos ⟨(full_iff _ _).mpr u,(full_iff _ _).mpr v⟩
  · intro a _ ha
    exact if_neg (fun m => ha (w a ⟨(full_iff _ _).mp m.1,(full_iff _ _).mp m.2⟩))
  · simp

/-- Desired ordered-pair weight of a block after deletion. -/
def target (s : Finset Survivor) (d : ℕ) (x y : Survivor) : ℝ :=
  if x = y then if x ∈ s then 32*d else 0
  else if x ∈ s ∧ y ∈ s then 208 else 0

/-- A surviving residue receives diagonal weight 288 across all blocks. -/
lemma diagonal (x : Survivor) : (∑ b, if x ∈ kept b then 32*(lost b : ℝ) else 0) = 288 := by
  have eq (b) : (if x ∈ kept b then 32*(lost b : ℝ) else 0) =
      ∑ z ∈ dead, if x.val ∈ full b ∧ z ∈ full b then (32:ℝ) else 0 := by
    simp only [kept_iff,lost_sum]
    by_cases e : x.val ∈ full b
    · simp only [e,if_true,true_and,Nat.cast_sum,Nat.cast_ite, Nat.cast_one,Nat.cast_zero,
        Finset.mul_sum,mul_ite,mul_one,mul_zero]
    · simp only [e,if_false,false_and,sum_const_zero]
  simp_rw [eq]
  rw [sum_comm]
  have m (z) (hz : z ∈ dead) : x.val ≠ z := by
    rintro rfl; exact mem_compl.mp x.property hz
  rw [sum_congr rfl (fun z hz => twice (m z hz) 32),sum_const,dead_card]
  norm_num

/-- Summing the block targets gives 288 on the diagonal and 208 elsewhere. -/
theorem aggregate (x y : Survivor) :
    (∑ b, target (kept b) (lost b) x y) = if x = y then 288 else 208 := by
  by_cases e : x = y
  · simpa only [e,target,if_true] using diagonal y
  simp only [target,if_neg e,kept_iff]
  exact twice (Subtype.val_injective.ne e) _

end

/-! A list with prescribed multiplicities.
Use ordered distinct slots, including equal outputs at distinct slots (sec:reuse). -/
set_option maxHeartbeats 900000

section
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
open scoped Classical

/-- Desired multiplicity of each surviving residue. -/
abbrev Values := Survivor → ℕ
/-- A twelve-entry list of surviving residues. -/
abbrev Row := Slot → Survivor
/-- Multiplicity of a residue in one list. -/
def count (w : Row) (x : Survivor) : ℝ := ∑ i, if w i = x then 1 else 0

/-- Count distinct ordered slots with a prescribed pair of values. -/
def off (w : Row) (x y : Survivor) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else if w i = x ∧ w j = y then 1 else 0

/-- Ordered-pair count from multiplicities after removing equal slot indices. -/
def charge (n : Values) (x y : Survivor) : ℝ :=
  (n x:ℝ)*n y - if x = y then (n x:ℝ) else 0

/-- Realize any histogram of total mass twelve by a list. -/
theorem histogram (n : Values) (h : ∑ x, n x = 12) :
    ∃ w : Row, ∀ x, count w x = n x := by
  let T := Σ x, Fin (n x)
  have k : Fintype.card Slot = Fintype.card T := by
    simp only [T,Fintype.card_sigma,Fintype.card_fin,h]
  let e := Fintype.equivOfCardEq k
  refine ⟨fun i => (e i).1,fun x => ?_⟩
  rw [count,Equiv.sum_comp e (fun t => if t.1 = x then (1:ℝ) else 0),Fintype.sum_sigma]
  rw [sum_eq_single x]
  · simp only [if_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  · intro y _ ne; simp only [if_neg ne,sum_const_zero]
  · simp

/-- The same-slot correction subtracts one copy of the diagonal multiplicity. -/
lemma off_eq (w : Row) (x y : Survivor) :
    off w x y = count w x*count w y - if x = y then count w x else 0 := by
  have h (i : Slot) :
      (∑ j, if i = j then (0:ℝ) else if w i = x ∧ w j = y then 1 else 0) =
      (if w i = x then 1 else 0)*count w y -
        (if x = y then (if w i = x then 1 else 0) else 0) := by
    have k (j : Slot) : (if i = j then (0:ℝ) else if w i = x ∧ w j = y then 1 else 0) =
        (if w i = x then 1 else 0)*(if w j = y then 1 else 0) -
          if i = j then (if x = y then (if w i = x then 1 else 0) else 0) else 0 := by
      by_cases b : i = j
      · subst j; by_cases a : w i = x <;> simp [a]
      · by_cases a : w i = x <;> simp [a,b]
    simp_rw [k]
    rw [sum_sub_distrib,← Finset.mul_sum,sum_ite_eq,if_pos (mem_univ _)]
    rfl
  simp only [off,h,sum_sub_distrib,← Finset.sum_mul,← ite_sum_zero,count]

/-- Realize the full ordered-pair count matrix of the histogram. -/
theorem realize (n : Values) (h : ∑ x, n x = 12) :
    ∃ w : Row, ∀ x y, off w x y = charge n x y := by
  obtain ⟨w,k⟩ := histogram n h
  exact ⟨w,fun x y => by rw [off_eq,k,k,charge]⟩

/-! Package the local lists with natural
ticket weights and a bound on the number of distinct tags (sec:reuse). -/

/-- A family with a specified number of weighted lists and the exact two-slot counts
of sec:reuse. -/
def Listings (S : Finset Survivor) (d n : ℕ) : Prop :=
  ∃ (w : Fin n → ℕ) (L : Fin n → Row),
    ∀ x y, (∑ i, (w i : ℝ)*off (L i) x y) = target S d x y

/-- Keep the exact size while enumerating a family of multiplicity vectors. -/
theorem make_exact {n : ℕ} {S : Finset Survivor} {d : ℕ} {I : Type} [Fintype I]
    (w : I → ℕ) (v : I → Values) (k : Fintype.card I = n)
    (h : ∀ i, ∑ x, v i x = 12)
    (e : ∀ x y, (∑ i, (w i:ℝ)*charge (v i) x y) = target S d x y) :
    Listings S d n := by
  subst n
  choose L hL using fun i => realize (v i) (h i)
  let t := (Fintype.equivFin I).symm
  refine ⟨w ∘ t,L ∘ t,fun x y => ?_⟩
  simp only [Function.comp_apply,hL]
  exact (t.sum_comp (fun i => (w i:ℝ)*charge (v i) x y)).trans (e x y)

/-- One copy of each surviving residue in a given set. -/
def basic (S : Finset Survivor) : Values := fun x => if x ∈ S then 1 else 0
/-- The basic histogram has mass equal to the set size. -/
lemma basic_sum (S : Finset Survivor) : ∑ x, basic S x = #S := by
  unfold basic; rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,mul_one]

/-- An intact block contributes its own list with weight 208. -/
theorem intact_exact {S : Finset Survivor} (h : #S = 12) : Listings S 0 1 := by
  apply make_exact (fun _ : Unit => 208) (fun _ => basic S) (by simp)
    (fun _ => (basic_sum _).trans h)
  intro x y
  rw [Fintype.sum_unique]
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> by_cases e : x = y <;>
    norm_num [charge,target,basic,hx,hy,e]

/-- Add one extra copy of the chosen surviving entry. -/
def extra (S : Finset Survivor) (i : S) (x : Survivor) : ℕ :=
  basic S x + if i.val = x then 1 else 0

/-- Duplicating one of eleven entries restores twelve slots. -/
lemma extra_sum {S : Finset Survivor} (h : #S = 11) (i : S) :
    ∑ x, extra S i x = 12 := by
  simp only [extra,sum_add_distrib,basic_sum,h,sum_ite_eq,mem_univ,if_true]

/-! When one entry is missing, duplicate
each of the eleven survivors in turn (sec:reuse). -/
section
variable {S : Finset Survivor} {x y : Survivor}

/-- The chosen surviving entry contributes its weight once. -/
lemma occurrence (hx : x ∈ S) (r : ℝ) : (∑ i : S, if i.val = x then r else 0) = r := by
  rw [sum_eq_single (⟨x,hx⟩ : S)]
  · exact if_pos rfl
  · exact fun i _ hi => if_neg fun e => hi (Subtype.ext e)
  · simp

/-- Duplicating each survivor in turn gives two diagonal pairs per entry. -/
lemma shortened_diag (hx : x ∈ S) : ∑ i : S, charge (extra S i) x x = 2 := by
  refine (sum_congr rfl ?_).trans (occurrence hx 2)
  intro i _
  by_cases e : i.val = x <;> norm_num [charge,extra,basic,hx,e]

/-- Every distinct pair occurs thirteen times across the shortened lists. -/
lemma shortened_pair (h : #S = 11) (hx : x ∈ S) (hy : y ∈ S) (e : x ≠ y) :
    ∑ i : S, charge (extra S i) x y = 13 := by
  have k (i : S) : charge (extra S i) x y =
      1+(if i.val = x then 1 else 0)+(if i.val = y then 1 else 0) := by
    by_cases a : i.val = x
    · have t : i.val ≠ y := by rwa [a]
      norm_num [charge,extra,basic,hx,hy,e,a,t]
    · by_cases t : i.val = y <;> norm_num [charge,extra,basic,hx,hy,e,e.symm,a,t]
  simp only [k,sum_add_distrib,occurrence hx,occurrence hy,sum_const,card_univ,
    Fintype.card_coe,h,nsmul_eq_mul]
  norm_num

/-- Duplicating a survivor never adds an absent entry. -/
lemma absent (hx : x ∉ S) (i : S) : extra S i x = 0 := by
  have q : i.val ≠ x := fun e => hx (e ▸ i.property)
  simp [extra,basic,hx,q]

/-- One list for each choice of the survivor to be duplicated. -/
theorem shortened_exact (h : #S = 11) : Listings S 1 11 := by
  apply make_exact (fun _ : S => 16) (extra S) (by rw [Fintype.card_coe,h]) (extra_sum h)
  intro a b
  rw [← Finset.mul_sum]
  by_cases ha : a ∈ S
  · by_cases e : a = b
    · subst b; rw [shortened_diag ha]; norm_num [target,ha]
    by_cases hb : b ∈ S
    · rw [shortened_pair h ha hb e]; norm_num [target,ha,hb,e]
    · simp [target,charge,e,hb,absent hb]
  · simp [target,charge,ha,absent ha]

end

/-! The exceptional block uses one list
with four copies each, and three constant lists (sec:reuse). -/
variable (S : Finset Survivor)

/-- Balanced and constant histograms for the three surviving entries. -/
def special : Option S → Values
  | none => fun x => 4*basic S x
  | some i => fun x => if i.val = x then 12 else 0

/-- Give the balanced list weight thirteen and each constant list weight one. -/
def howMany : Option S → ℕ
  | none => 13
  | some _ => 1

/-- Each exceptional histogram fills twelve slots. -/
lemma special_sum (h : #S = 3) (i : Option S) : ∑ x, special S i x = 12 := by
  cases i with
  | none => simp only [special,← Finset.mul_sum,basic_sum,h]; rfl
  | some i => simp [special]

/-- The constant lists contribute 132 ordered pairs at each surviving diagonal entry. -/
lemma constant_sum (x y : Survivor) :
    (∑ i : S, (howMany S (some i):ℝ)*charge (special S (some i)) x y) =
      if x = y ∧ x ∈ S then 132 else 0 := by
  by_cases e : x = y
  · subst y
    by_cases a : x ∈ S
    · rw [if_pos ⟨rfl,a⟩]
      refine (sum_congr rfl ?_).trans (occurrence a 132)
      intro i _
      by_cases t : i.val = x <;> norm_num [charge,special,howMany,t]
    have k (i : S) : i.val ≠ x := fun h => a (h ▸ i.property)
    simp only [charge,special,k,if_false,Nat.cast_zero,sub_zero,mul_zero,
      if_true,sum_const_zero,a,and_false]
  rw [if_neg (fun h => e h.1)]
  refine sum_eq_zero fun i _ => ?_
  by_cases a : i.val = x <;> simp [charge,special,a,e]

/-- The special list and three constant lists are the only four entries needed
for the home block. -/
theorem triple_exact (h : #S = 3) : Listings S 9 4 := by
  apply make_exact (howMany S) (special S)
    (by rw [Fintype.card_option,Fintype.card_coe,h]) (special_sum S h)
  intro x y
  rw [Fintype.sum_option,constant_sum]
  by_cases e : x = y
  · subst y
    by_cases a : x ∈ S <;> norm_num [special,howMany,charge,target,basic,a]
  by_cases a : x ∈ S <;> by_cases b : y ∈ S <;>
    norm_num [special,howMany,charge,target,basic,a,b,e]

/-- The three block sizes in sec:reuse contribute one, eleven or four lists. -/
def listCount (d : ℕ) := if d = 9 then 4 else 1+10*d

/-- Construct the lists with the exact count for the number of deletions. -/
theorem lists_exact (b : Block) : Listings (kept b) (lost b) (listCount (lost b)) := by
  have k := sizes b
  rcases losses b with h|h|h <;> rw [h]
  · exact intact_exact (by omega)
  · exact shortened_exact (by omega)
  · exact triple_exact _ (by omega)

end

/-! Concatenate the lists and recover the
pair distribution by expanding an arbitrary function in indicators (sec:reuse). -/
set_option maxRecDepth 512
set_option synthInstance.maxSize 4096
open scoped Classical

/-- Alphabet of the 29-bit block tag. -/
abbrev Tag := Fin (2^29)

/-- Weighted list family with the prescribed ordered-pair counts and tag capacity. -/
structure Tickets where
  T : Type
  [enum : Fintype T]
  fits : Fintype.card T ≤ Fintype.card Tag
  w : T → ℕ
  L : T → Row
  counts : ∀ x y, ∑ i, (w i:ℝ)*off (L i) x y = if x = y then 288 else 208

attribute [instance] Tickets.enum

/-- The home block contributes four entries instead of the 91 allowed by the
linear upper bound. All other blocks meet that bound. -/
lemma adjusted (b : Block) :
    listCount (lost b) + (if b = home then 87 else 0) = 1 + 10*lost b := by
  by_cases e : b = home
  · subst b
    rw [home_loss,if_pos rfl]
    decide
  · have v : lost b ≠ 9 := by have := other_loss e; omega
    rw [if_neg e,listCount,if_neg v,add_zero]

/-- The correction in sec:reuse is paid on just one member of the family. -/
private lemma single_correction {B : Type} [Fintype B] [DecidableEq B] (x : B) :
    (∑ b, if b = x then 87 else 0 : ℕ) = 87 := by
  simp

/-- Sum the local counts in sec:reuse before specializing to the large block type. -/
private lemma ticket_sum {B : Type} [Fintype B] [DecidableEq B] (x : B) (c n : B → ℕ)
    (h : ∀ b, n b + (if b = x then 87 else 0) = 1+10*c b)
    (u : Fintype.card B = 520635858) (k : ∑ b, c b = 214488) :
    ∑ b, n b = 522780651 := by
  have e : (∑ b, (n b + if b = x then 87 else 0)) =
      ∑ b, (1 + 10*c b) := sum_congr rfl (fun b _ => h b)
  rw [sum_add_distrib,sum_add_distrib,single_correction x,
    sum_const,card_univ,u,smul_eq_mul,← Finset.mul_sum,k] at e
  omega

/-- The exact number of indices before padding to the 29-bit alphabet. -/
theorem tag_count : ∑ b, listCount (lost b) = 522780651 :=
  ticket_sum home lost (fun b => listCount (lost b)) adjusted size budget_eq

/-- The lists realizing the joint law have the advertised number of indices. -/
theorem exact_tickets : ∃ t : Tickets, Fintype.card t.T = 522780651 := by
  have h := lists_exact
  unfold Listings at h
  choose w L e using h
  let T := Σ b, Fin (listCount (lost b))
  have card : Fintype.card T = 522780651 := by
    simp only [T,Fintype.card_sigma,Fintype.card_fin,tag_count]
  have fit : Fintype.card T ≤ Fintype.card Tag := by
    rw [card,Fintype.card_fin]
    decide
  have counts (x y : Survivor) :
      (∑ i : T, (w i.1 i.2 : ℝ)*off (L i.1 i.2) x y) = if x = y then 288 else 208 := by
    rw [Fintype.sum_sigma]
    exact (sum_congr rfl fun i _ => e i x y).trans (aggregate x y)
  exact ⟨⟨T,fit,fun i => w i.1 i.2,fun i => L i.1 i.2,counts⟩,card⟩

/-- Concatenate the local families and sum their pair counts. -/
theorem exists_tickets : Nonempty Tickets := by
  obtain ⟨t,_⟩ := exact_tickets
  exact ⟨t⟩

section

/-- Sum an observable over distinct ordered slots in a list. -/
def observe {A : Type} (w : Slot → A) (f : A → A → ℝ) :=
  ∑ i, ∑ j, if i = j then 0 else f (w i) (w j)

/-- Regroup the ordered slot sum by its two reported values. -/
lemma expand (w : Row) (f : Survivor → Survivor → ℝ) :
    observe w f = ∑ x, ∑ y, off w x y*f x y := by
  unfold off observe
  simp only [Finset.sum_mul]
  simp_rw [sum_comm (s:=univ (α:=Survivor)) (t:=univ (α:=Slot))]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases e : i = j
  · simp only [if_pos e,zero_mul,sum_const_zero]
  simp only [if_neg e,ite_mul,one_mul,zero_mul,ite_and]
  simp

namespace Tickets
variable (t : Tickets)

/-- Compute the weighted observable from the exact diagonal and off-diagonal counts. -/
theorem expected (f : Survivor → Survivor → ℝ) :
    (∑ i, (t.w i:ℝ)*observe (t.L i) f) =
      ∑ x, ∑ y, (if x = y then 288 else 208)*f x y := by
  simp_rw [expand,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp only [← mul_assoc,← Finset.sum_mul,t.counts]

end Tickets

end

/-! Total ticket count and the normalized
law on the lists (sec:reuse). -/
section

/-- Each entry occurs eleven times as the first slot of a distinct ordered pair. -/
lemma observe_left {A : Type} (w : Slot → A) (f : A → ℝ) :
    observe w (fun x _ => f x) = 11*(∑ i, f (w i)) := by
  rw [observe,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have e (j : Slot) : (if i = j then 0 else f (w i)) =
      f (w i) - if i = j then f (w i) else 0 := by split <;> simp
  simp only [e,sum_sub_distrib,sum_const,sum_ite_eq,mem_univ,if_true,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  ring

/-- Weight of the independent uniform component of the distinct-slot law. -/
def factor : ℝ := 3407872/3407877

namespace Tickets
variable (t : Tickets)

/-- Split the weighted sum into a uniform term and a diagonal correction. -/
theorem expanded (f : Survivor → Survivor → ℝ) :
    (∑ i, (t.w i:ℝ)*observe (t.L i) f) =
      208*(∑ x, ∑ y, f x y)+80*(∑ x, f x x) := by
  rw [t.expected]
  have e (x y : Survivor) : (if x = y then 288 else 208)*f x y =
      208*f x y + if x = y then 80*f x y else 0 := by split <;> ring
  simp only [e,sum_add_distrib,sum_ite_eq,mem_univ,if_true,Finset.mul_sum]

/-- The total integer weight of the chosen list family is fixed. -/
lemma total : (∑ i, (t.w i:ℝ)) = 108285394944 := by
  have h := t.expanded (fun _ _ => 1)
  have u (w : Row) : observe w (fun _ _ => 1) = 132 := by
    rw [observe_left w (fun _ => 1),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
  simp only [u,← Finset.sum_mul,sum_const,card_univ,survivor_card,nsmul_eq_mul,Nat.cast_ofNat] at h
  linarith only [h]

/-- Draw a list with probability proportional to its ticket weight. -/
def law : Draw t.T where
  w i := (t.w i:ℝ)/108285394944
  pos _ := by positivity
  total := by rw [← sum_div,t.total]; norm_num

/-- The normalized list draw has rational weights. -/
theorem odds : FiniteOdds t.law :=
  fun i => ⟨t.w i,108285394944,by decide,by simp only [law,Nat.cast_ofNat]⟩

end Tickets

end

/-! The exact law is a convex combination
of the uniform product and the uniform diagonal (sec:reuse). -/
section

/-- Obtain a surviving index from the exact positive count. -/
scoped instance : Nonempty Survivor := Fintype.card_pos_iff.mp (by rw [survivor_card]; decide)

/-- Average over the 132 ordered pairs of distinct positions. -/
def pair {A : Type} (w : Slot → A) (f : A → A → ℝ) := observe w f/132

namespace Tickets
variable (t : Tickets)

/-- Compute the two-entry law as a mixture of the uniform product and diagonal. -/
theorem pairLaw (f : Survivor → Survivor → ℝ) :
    t.law.E (fun i => pair (t.L i) f) =
      factor*((Draw.uniform Survivor).E (fun x => (Draw.uniform Survivor).E (f x))) +
      (1-factor)*((Draw.uniform Survivor).E fun x => f x x) := by
  simp only [Draw.E,law,pair,div_mul_div_comm,← sum_div,t.expanded,Draw.uniform,
    ← Finset.mul_sum,survivor_card,Nat.cast_ofNat,factor]
  ring

end Tickets

/-- A bijective relabeling preserves the uniform product expectation. -/
lemma uniform_pair {A F : Type} [Fintype A] [Fintype F] [Nonempty A] [Nonempty F]
    (e : A ≃ F) (f : F → F → ℝ) :
    (Draw.uniform A).E (fun x => (Draw.uniform A).E (fun y => f (e x) (e y))) =
    (Draw.uniform F).E (fun x => (Draw.uniform F).E (f x)) := by
  have k (x) := uniform_equiv e (f x)
  simp_rw [k]
  exact uniform_equiv e (fun x => (Draw.uniform F).E (f x))

/-- The first entry of an ordered pair has the uniform slot marginal. -/
lemma left {A : Type} (v : Slot → A) (f : A → ℝ) :
    pair v (fun x _ => f x) = (Draw.uniform Slot).E (fun i => f (v i)) := by
  rw [pair,observe_left]
  simp only [Draw.E,Draw.uniform,Fintype.card_fin,← Finset.mul_sum,Nat.cast_ofNat]
  ring

end

/-! Transfer the ticket draw into the
actual 29-bit field of the batch prompt, with zero mass on unused tags (sec:reuse). -/

/-- A rational draw on 29-bit tags and twelve field entries realizing the pair law. -/
structure Design (F : Type) [Fintype F] [Nonempty F] where
  p : Draw Tag
  rational : FiniteOdds p
  R : Tag → Slot → F
  joint : ∀ f : F → F → ℝ, p.E (fun t => pair (R t) f) =
    factor*((Draw.uniform F).E (fun x => (Draw.uniform F).E (f x))) +
      (1-factor)*((Draw.uniform F).E fun x => f x x)

variable {F : Type} [Fintype F] [Nonempty F]

/-- Assign the weighted families to actual tags and give unused tags zero probability. -/
theorem design (q : Fintype.card F = 2^18) : Nonempty (Design F) := by
  obtain ⟨t⟩ := exists_tickets
  obtain ⟨k⟩ := Function.Embedding.nonempty_of_card_le t.fits
  let e : Survivor ≃ F := Fintype.equivOfCardEq (by rw [survivor_card,q];decide)
  let w := fun i j => e (t.L i j)
  let R := Function.extend k w (Classical.arbitrary (Tag → Slot → F))
  refine ⟨⟨t.law.map k,t.odds.map _,R,fun f => ?_⟩⟩
  have u (i) : R (k i) = w i := k.injective.extend_apply _ _ i
  simp only [Draw.map_E,u]
  have m := t.pairLaw (fun x y => f (e x) (e y))
  rw [uniform_pair e f,uniform_equiv e (fun x => f x x)] at m
  exact m

namespace Design
variable (d : Design F)

/-- A uniformly selected slot under the tag law gives a uniform field element. -/
theorem single (f : F → ℝ) :
    d.p.E (fun t => (Draw.uniform Slot).E fun i => f (d.R t i)) = (Draw.uniform F).E f := by
  have m := d.joint (fun x _ => f x)
  simp only [left,Draw.const] at m
  rw [m]; ring

/-- The distinct-slot expectation dominates the indicated fraction of the independent law. -/
theorem dominate {f : F → F → ℝ} (h : ∀ x y, 0 ≤ f x y) :
    factor*((Draw.uniform F).E (fun x => (Draw.uniform F).E (f x))) ≤
      d.p.E (fun t => pair (d.R t) f) := by
  rw [d.joint]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num [factor]) (Draw.nn _ fun x => h x x))

end Design

end MIPStar.GapFormal.ScalePrice.Prism
