import Connes.HalfGap.Base

/-! Only co-located products need to be interpolated. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Chip
open Finset ScalePrice
open ScalePrice.Feed (Width)
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F X Y I J : Type} [Field F]

abbrev Chunk (F : Type) := Fin 4 → F

/-- A linear combination of terms of degree at most two at a single point per term. -/
inductive Formula : ((I → Chunk F) → F) → Prop
  | const (r : F) : Formula (fun _ => r)
  | read (i : I) (j : Fin 4) : Formula (fun v => v i j)
  | product (i : I) (j k : Fin 4) : Formula (fun v => v i j * v i k)
  | add {f g} : Formula f → Formula g → Formula (fun v => f v + g v)
  | scale {f} (r : F) : Formula f → Formula (fun v => r*f v)
  | sum {T : Type} [Fintype T] {f : T → _} :
      (∀ i, Formula (f i)) → Formula (fun v => ∑ i, f i v)

namespace Formula
variable {f g : (I → Chunk F) → F}

lemma sq (i : I) (k : Fin 4) : Formula (F:=F) (fun v => (v i k)^2) := by
  simpa only [pow_two] using (product (F:=F) i k k)

lemma sub (h : Formula f) (k : Formula g) : Formula (fun v => f v - g v) := by
  simpa only [sub_eq_add_neg,neg_one_mul] using h.add (k.scale (-1))

lemma reindex (h : Formula f) (e : I → J) : Formula (fun v => f (v ∘ e)) := by
  induction h with
  | const c => exact const _
  | read i j => exact read (e i) j
  | product i j k => exact product (e i) j k
  | add _ _ a b => exact a.add b
  | scale _ _ a => exact a.scale _
  | @sum T _ u _ a => exact sum (f:=fun i v => u i (v ∘ e)) a
end Formula
end MIPStar.GapFormal.HalfGap.Chip
end

/-! Record blocks with co-located products. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Chip
open Finset ScalePrice
open ScalePrice.Feed (Width)
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F X Y I J : Type} [Field F]

/-- Correct values at all cells, before imposing any equations (sec:packing). -/
structure Bank (F X : Type) where
  I : Type
  [finite : Fintype I]
  val : X → I → Chunk F
attribute [instance] Bank.finite

namespace Bank
variable (a b : Bank F X)

/-- Number of field cells used by a bank (sec:packing). -/
def count := Fintype.card a.I

/-- Correct values can be read off another bank by reindexing (sec:packing). -/
instance : LE (Bank F X) := ⟨fun u v => ∃ p : u.I → v.I, ∀ x, v.val x ∘ p = u.val x⟩

/-- Order banks by the ability to select every cell of the smaller one (sec:packing). -/
instance : Preorder (Bank F X) where
  le_refl _ := ⟨id,fun _ => rfl⟩
  le_trans _ _ _ h k := by
    obtain ⟨p,hp⟩ := h
    obtain ⟨q,hq⟩ := k
    exact ⟨q ∘ p,fun x => by rw [← Function.comp_assoc,hq,hp]⟩

/-- Store two banks on disjoint sets of indices (sec:packing). -/
def join : Bank F X where
  I := a.I ⊕ b.I
  val x := Sum.elim (a.val x) (b.val x)

omit [Field F] in
/-- Select the first bank from a joined bank (sec:packing). -/
lemma left : a ≤ a.join b := ⟨Sum.inl,fun _ => rfl⟩

omit [Field F] in
/-- Select the second bank from a joined bank (sec:packing). -/
lemma right : b ≤ a.join b := ⟨Sum.inr,fun _ => rfl⟩

omit [Field F] in
/-- A bank containing both families also contains their join (sec:packing). -/
lemma joined {a b c : Bank F X} (k : a ≤ c) (l : b ≤ c) : a.join b ≤ c := by
  obtain ⟨p,hp⟩ := k
  obtain ⟨q,hq⟩ := l
  refine ⟨Sum.elim p q,fun x => ?_⟩
  funext i
  cases i with
  | inl i => exact congrFun (hp x) i
  | inr i => exact congrFun (hq x) i

omit [Field F] in
/-- Joining banks adds their cell counts (sec:packing). -/
lemma count_join : (a.join b).count = a.count + b.count :=
  Fintype.card_sum

/-- A block using only the first field. -/
def Single : Prop := ∀ x i j, a.val x i j = a.val x i 0

/-- Blocks using just the first two places. -/
def Twin : Prop := ∀ x i j, j ≠ 1 → a.val x i j = a.val x i 0

omit [Field F] in
lemma combine {a b : Bank F X} (k : a.Twin) (l : b.Twin) : (a.join b).Twin := by
  rintro x (i|i)
  · exact k x i
  · exact l x i

omit [Field F] in
lemma unite {a b : Bank F X} (k : a.Single) (l : b.Single) : (a.join b).Single := by
  rintro x (i|i)
  · exact k x i
  · exact l x i
end Bank
end MIPStar.GapFormal.HalfGap.Chip
end

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Chip
open Finset ScalePrice
open ScalePrice.Feed (Width)
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F X Y I J : Type} [Field F]

/-- A scalar readable by a quadratic formula on the correct record (sec:packing). -/
def Seen (a : Bank F X) (f : X → F) := ∃ r : (a.I → Chunk F) → F, Formula r ∧ ∀ x, r (a.val x) = f x

namespace Seen
variable {a b c : Bank F X} {f g : X → F}

/-- Read a stored cell as a quadratic expression (sec:packing). -/
lemma read (a : Bank F X) (i : a.I) : Seen a (fun x => a.val x i 0) :=
  ⟨_,Formula.read i 0,fun _ => rfl⟩

lemma pair (a : Bank F X) (i : a.I) (j k : Fin 4) :
    Seen a (fun x => a.val x i j*a.val x i k) := ⟨_,Formula.product i j k,fun _ => rfl⟩

/-- Represent a constant without adding cells (sec:packing). -/
lemma const (r : F) : Seen a (fun _ => r) := ⟨_,Formula.const r,fun _ => rfl⟩

/-- Transfer a computed expression along pointwise equality (sec:packing). -/
lemma congr (h : Seen a f) (k : ∀ x, f x = g x) : Seen a g := funext k ▸ h

/-- Reuse a computed expression after enlarging the bank (sec:packing). -/
lemma mono (h : Seen a f) (k : a ≤ b) : Seen b f := by
  obtain ⟨p,hp⟩ := k
  obtain ⟨r,hr,e⟩ := h
  exact ⟨_,hr.reindex p,fun x => by rw [hp,e]⟩

/-- Add computed field expressions (sec:packing). -/
lemma add (h : Seen a f) (k : Seen a g) : Seen a (fun x => f x + g x) := by
  obtain ⟨r,hr,e⟩ := h
  obtain ⟨t,ht,d⟩ := k
  exact ⟨_,hr.add ht,fun x => by rw [e,d]⟩

/-- Subtract computed field expressions (sec:packing). -/
lemma sub (h : Seen a f) (k : Seen a g) : Seen a (fun x => f x - g x) := by
  obtain ⟨r,hr,e⟩ := h
  obtain ⟨t,ht,d⟩ := k
  exact ⟨_,hr.sub ht,fun x => by rw [e,d]⟩

/-- Multiply a computed field expression by a constant (sec:packing). -/
lemma scale (r : F) (h : Seen a f) : Seen a (fun x => r * f x) := by
  obtain ⟨u,h,e⟩ := h
  exact ⟨_,h.scale _,fun x => by rw [e]⟩

/-- Compute a finite sum of available expressions (sec:packing). -/
lemma sum [Fintype I] {u : I → X → F} (h : ∀ i, Seen a (u i)) :
    Seen a (fun x => ∑ i, u i x) := by
  choose r hr e using h
  exact ⟨_,Formula.sum hr,fun x => by simp only [e]⟩
end Seen
end MIPStar.GapFormal.HalfGap.Chip
end

/-! Record blocks with co-located products. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Chip
open Finset ScalePrice
open ScalePrice.Feed (Width)
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F X Y I J : Type} [Field F]

/-- Every linear observation of the vector has a quadratic expression (sec:packing). -/
def View (a : Bank F X) {A : Type} [AddCommGroup A] [Module F A] (u : X → A) :=
  ∀ l : A →ₗ[F] F, Seen a (fun x => l (u x))
variable {a b c : Bank F X} {f g : X → F}
variable {A B C : Type} [AddCommGroup A] [Module F A]
    [AddCommGroup B] [Module F B] [AddCommGroup C] [Module F C]
    {u v : X → A} {w : X → B}

/-- A scalar expression provides every linear observation of its value (sec:packing). -/
lemma Seen.view (h : Seen a f) : View a f := by
  intro l
  refine (h.scale (l 1)).congr fun x => ?_
  rw [mul_comm,← smul_eq_mul,← map_smul,smul_eq_mul,mul_one]

namespace View

/-- Use the identity observation to recover a scalar expression (sec:packing). -/
lemma seen (h : View a f) : Seen a f := h LinearMap.id

/-- A constant vector is available in every bank (sec:packing). -/
lemma const (u : A) : View a (fun _ => u) := fun _ => Seen.const _

/-- Retain the vector observations in a larger bank (sec:packing). -/
lemma mono (h : View a u) (k : a ≤ b) : View b u := fun l => (h l).mono k

/-- Transport the available observations by pointwise equality (sec:packing). -/
lemma congr (h : View a u) (e : ∀ x, u x = v x) : View a v := funext e ▸ h

/-- Apply any fixed linear map to an available vector (sec:packing). -/
lemma linear (h : View a u) (p : A →ₗ[F] B) : View a (fun x => p (u x)) :=
  fun l => h (l.comp p)

/-- Add vectors without extra cells (sec:packing). -/
lemma add (h : View a u) (k : View a v) : View a (fun x => u x + v x) :=
  fun l => ((h l).add (k l)).congr fun _ => (map_add ..).symm

/-- Subtract vectors without extra cells (sec:packing). -/
lemma sub (h : View a u) (k : View a v) : View a (fun x => u x - v x) :=
  fun l => ((h l).sub (k l)).congr fun _ => (map_sub ..).symm

/-- Read the first component of an available pair (sec:packing). -/
lemma fst {p : X → A × B} (h : View a p) : View a (fun x => (p x).1) :=
  h.linear (LinearMap.fst ..)

/-- Read the second component of an available pair (sec:packing). -/
lemma snd {p : X → A × B} (h : View a p) : View a (fun x => (p x).2) :=
  h.linear (LinearMap.snd ..)

/-- Combine two available vectors into a pair (sec:packing). -/
lemma pair (h : View a u) (k : View a w) : View a (fun x => (u x,w x)) := by
  intro l
  refine ((h (l.comp (LinearMap.inl ..))).add (k (l.comp (LinearMap.inr ..)))).congr ?_
  intro x
  simp only [LinearMap.comp_apply,← map_add,LinearMap.inl_apply,LinearMap.inr_apply,
    Prod.mk_add_mk,add_zero,zero_add]
end View
end MIPStar.GapFormal.HalfGap.Chip
end

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Chip
open Finset ScalePrice
open ScalePrice.Feed (Width)
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F X Y I J : Type} [Field F]
variable {a b c : Bank F X} {f g : X → F}
variable {A B C : Type} [AddCommGroup A] [Module F A]
    [AddCommGroup B] [Module F B] [AddCommGroup C] [Module F C]
    {u v : X → A} {w : X → B}

namespace View

/-- Read one entry of an available vector array (sec:packing). -/
lemma atIndex {z : X → I → A} (h : View a z) (i : I) : View a (fun x => z x i) :=
  h.linear (LinearMap.proj i)

/-- Form the sum of available vectors (sec:packing). -/
lemma sum [Fintype I] {z : I → X → A} (h : ∀ i, View a (z i)) :
    View a (fun x => ∑ i, z i x) := by
  intro l
  simp only [map_sum]
  exact Seen.sum (u:=fun i x => l (z i x)) fun i => h i l

/-- Assemble indexed vectors when every component is available (sec:packing). -/
lemma array [Fintype I] {z : X → I → A} (h : ∀ i, View a (fun x => z x i)) :
    View a z := by
  let p i := LinearMap.single F (fun _ : I => A) i
  refine (sum (z:=fun i x => p i (z x i)) (fun i => (h i).linear (p i))).congr fun x => ?_
  exact LinearMap.sum_single_apply (fun _ : I => A) (z x)

/-- Assemble a field vector from scalar expressions (sec:packing). -/
lemma fields [Fintype I] {z : X → I → F} (h : ∀ i, Seen a (fun x => z x i)) :
    View a z := array fun i => (h i).view

/-- A bank exposes its entire stored vector (sec:packing). -/
lemma bank (a : Bank F X) : View a (fun x i => a.val x i 0) := fields (Seen.read a)

end View
end MIPStar.GapFormal.HalfGap.Chip
end

/-! Record blocks with co-located products. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Chip
open Finset ScalePrice
open ScalePrice.Feed (Width)
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F X Y I J : Type} [Field F]

/-- A checker has one residual per component of each block. -/
structure Rules (F I T : Type) [Field F] where
  err : T → Fin 4 → (I → Chunk F) → F
  safe : ∀ t k, Formula (err t k)

namespace Rules
variable {R S T : Type} (r : Rules F I R)

/-- Require all local discrepancy equations to vanish (sec:packed). -/
def Holds (v : I → Chunk F) := ∀ t k, r.err t k v = 0

/-- Transport local equations to a new indexing of their inputs (sec:packed). -/
def move (p : I → J) : Rules F J R where
  err t k v := r.err t k (v ∘ p)
  safe t k := (r.safe t k).reindex p

/-- Combine two collections of equations on the same cells (sec:packed). -/
def both (s : Rules F I S) : Rules F I (R ⊕ S) where
  err := Sum.elim r.err s.err
  safe t k := by
    cases t with
    | inl i => exact r.safe i k
    | inr i => exact s.safe i k

/-- The combined equations enforce both original collections (sec:packed). -/
lemma both_iff (s : Rules F I S) (v : I → Chunk F) :
    (r.both s).Holds v ↔ r.Holds v ∧ s.Holds v := by
  constructor
  · exact fun h => ⟨fun i => h (.inl i), fun i => h (.inr i)⟩
  · rintro ⟨h,k⟩ (i|j)
    · exact h i
    · exact k j

/-- Assemble a dependent family of local equation systems (sec:packed). -/
def all {P : T → Type} (f : ∀ t, Rules F I (P t)) : Rules F I (Σ t, P t) where
  err j := (f j.1).err j.2
  safe j := (f j.1).safe j.2

/-- The assembled system holds exactly when every component holds (sec:packed). -/
lemma all_iff {P : T → Type} (f : ∀ t, Rules F I (P t)) (v : I → Chunk F) :
    (all f).Holds v ↔ ∀ t, (f t).Holds v :=
  ⟨fun h t i => h ⟨t,i⟩,fun h j => h j.1 j.2⟩

/-- Use identically zero tests for unrestricted entries (sec:packed). -/
def blank : Rules F I R where
  err _ _ _ := 0
  safe _ _ := Formula.const 0
end Rules
end MIPStar.GapFormal.HalfGap.Chip
end

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Chip
open Finset ScalePrice
open ScalePrice.Feed (Width)
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F X Y I J : Type} [Field F]

/-- A complete local equation system for the image of a bank (sec:packed). -/
def Legal (a : Bank F X) :=
  ∃ r : Rules F a.I a.I, ∀ z, r.Holds z ↔ ∃ x, z = a.val x

/-- Given the values on the first bank, the equations force the second bank exactly. An honest
extension always satisfies them (sec:packed). -/
def Pins (a b : Bank F X) :=
  ∃ r : Rules F (a.I ⊕ b.I) b.I, ∀ x z,
    z ∘ Sum.inl = a.val x → (r.Holds z ↔ z ∘ Sum.inr = b.val x)
variable {a b c : Bank F X} {f g : X → F}

omit [Field F] in
/-- Split a vector equality on a disjoint union into its two restrictions (sec:packed). -/
lemma joined_iff (y : I → Chunk F) (z : J → Chunk F)
    (v : I ⊕ J → Chunk F) :
    v = Sum.elim y z ↔ v ∘ Sum.inl = y ∧ v ∘ Sum.inr = z := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl⟩
  · rintro ⟨l,r⟩
    funext i
    cases i with
    | inl i => exact congrFun l i
    | inr i => exact congrFun r i

/-- Extending a legal bank by uniquely forced data preserves legality (sec:packed). -/
lemma Legal.extend (h : Legal a) (k : Pins a b) : Legal (a.join b) := by
  obtain ⟨r,u⟩ := h
  obtain ⟨s,v⟩ := k
  refine ⟨(r.move Sum.inl).both s, fun z => ?_⟩
  rw [Rules.both_iff]
  change r.Holds (z ∘ Sum.inl) ∧ _ ↔ ∃ x, z = Sum.elim (a.val x) (b.val x)
  rw [u]
  constructor
  · rintro ⟨⟨x,l⟩,e⟩
    exact ⟨x,(joined_iff ..).mpr ⟨l,(v x z l).mp e⟩⟩
  · rintro ⟨x,rfl⟩
    exact ⟨⟨x,rfl⟩,(v x _ rfl).mpr rfl⟩
end MIPStar.GapFormal.HalfGap.Chip
end

/-! Record blocks with co-located products. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Chip
open Finset ScalePrice
open ScalePrice.Feed (Width)
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F X Y I J : Type} [Field F]
variable {a b c : Bank F X} {f g : X → F}

namespace Pins

/-- Compose forced extensions when the later one uses the earlier values (sec:packing). -/
lemma seq (h : Pins a b) (k : Pins (a.join b) c) : Pins a (b.join c) := by
  obtain ⟨r,u⟩ := h
  obtain ⟨s,v⟩ := k
  let p : a.I ⊕ b.I → a.I ⊕ b.I ⊕ c.I := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)
  let q : (a.I ⊕ b.I) ⊕ c.I → a.I ⊕ b.I ⊕ c.I := Sum.elim p (Sum.inr ∘ Sum.inr)
  refine ⟨(r.move p).both (s.move q),fun x z hz => ?_⟩
  rw [Rules.both_iff]
  change r.Holds (z ∘ p) ∧ s.Holds (z ∘ q) ↔ z ∘ Sum.inr = Sum.elim (b.val x) (c.val x)
  rw [u x _ hz,joined_iff]
  exact and_congr_right fun l => v x _ ((joined_iff ..).mpr ⟨hz,l⟩)

/-- Extra intact cells are harmless (sec:packing). -/
lemma larger (h : Pins a c) (k : a ≤ b) : Pins b c := by
  obtain ⟨r,u⟩ := h
  obtain ⟨p,hp⟩ := k
  refine ⟨r.move (Sum.map p id),fun x z hz => u x _ ?_⟩
  change (z ∘ Sum.inl) ∘ p = _
  rw [hz,hp]

/-- Combine two independently forced extensions of a common bank (sec:packing). -/
lemma parallel (h : Pins a b) (k : Pins a c) : Pins a (b.join c) :=
  h.seq (k.larger (Bank.left ..))
end Pins
end MIPStar.GapFormal.HalfGap.Chip
end

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Chip
open Finset ScalePrice
open ScalePrice.Feed (Width)
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F X Y I J : Type} [Field F]
variable [Fintype I] (d : I → Bank F X)

/-- Allocate the dependent union of a finite family of banks (sec:packing). -/
def family : Bank F X where
  I := Σ i, (d i).I
  val x j := (d j.1).val x j.2

omit [Field F] in
/-- The cell count of a family is the sum of the component counts (sec:packing). -/
lemma count_family : (family d).count = ∑ i, (d i).count := Fintype.card_sigma

omit [Field F] in
/-- Select any component from the family bank (sec:packing). -/
lemma included (i : I) : d i ≤ family d := ⟨fun j => (⟨i,j⟩ : Σ k, (d k).I),fun _ => rfl⟩

/-- Independent forced extensions assemble into a forced family (sec:packing). -/
lemma Pins.all {a : Bank F X} (h : ∀ i, Pins a (d i)) : Pins a (family d) := by
  choose r hr using h
  let p (i : I) : a.I ⊕ (d i).I → a.I ⊕ (family d).I :=
    Sum.map id (fun j => (⟨i,j⟩ : Σ k, (d k).I))
  refine ⟨Rules.all (fun i => (r i).move (p i)),fun x z hz => ?_⟩
  rw [Rules.all_iff]
  constructor
  · intro k
    funext j
    exact congrFun ((hr j.1 x (z ∘ p j.1) hz).mp (k j.1)) j.2
  intro k i
  exact (hr i x (z ∘ p i) hz).mpr (funext fun t => congrFun k ⟨i,t⟩)
end MIPStar.GapFormal.HalfGap.Chip
end

/-! Record blocks with co-located products. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Chip
open Finset ScalePrice
open ScalePrice.Feed (Width)
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F X Y I J : Type} [Field F]

/-- Spend at most n additional cells to expose the observations P. Both old and new cells remain
available in larger circuits (sec:packing). -/
def Can (a : Bank F X) (n : ℕ) (P : Bank F X → Prop) :=
  ∃ b : Bank F X, Pins a b ∧ b.count ≤ n ∧ b.Twin ∧ ∀ c, a ≤ c → b ≤ c → P c
variable {a b c : Bank F X} {f g : X → F}
variable {m n : ℕ} {P Q : Bank F X → Prop}

namespace Can

/-- Increase a storage allowance without losing the construction (sec:packing). -/
lemma cost (h : Can a m P) (k : m ≤ n) : Can a n P := by
  obtain ⟨b,r,l,L,t⟩ := h
  exact ⟨b,r,l.trans k,L,t⟩

/-- Weaken the required output property by implication (sec:packing). -/
lemma map (h : Can a n P) (k : ∀ b, a ≤ b → P b → Q b) : Can a n Q := by
  obtain ⟨b,r,l,L,t⟩ := h
  exact ⟨b,r,l,L,fun c u v => k c u (t c u v)⟩

/-- Reuse the construction from a bank containing the original cells (sec:packing). -/
lemma larger (h : Can a n P) (k : a ≤ b) : Can b n P := by
  obtain ⟨c,r,l,L,t⟩ := h
  exact ⟨c,r.larger k,l,L,fun d u v => t d (k.trans u) v⟩

/-- Obtain an already available property with zero extra storage (sec:packing). -/
lemma pure (h : ∀ b, a ≤ b → P b) : Can a 0 P := by
  let b : Bank F X := ⟨Empty,fun _ i => i.elim⟩
  refine ⟨b,⟨Rules.blank,fun _ _ _ => ?_⟩,?_,fun _ i => i.elim,fun c k _ => h c k⟩
  · exact ⟨fun _ => funext fun i => Empty.elim i,fun _ _ _ => rfl⟩
  · simp [Bank.count,b]

/-- Compose two constructions with additive storage allowances (sec:packing). -/
lemma seq (h : Can a m P) (k : ∀ b, a ≤ b → P b → Can b n Q) : Can a (m+n) Q := by
  obtain ⟨b,r,l,L,t⟩ := h
  obtain ⟨c,s,g,G,f⟩ := k (a.join b) (Bank.left ..) (t _ (Bank.left ..) (Bank.right ..))
  refine ⟨b.join c,r.seq s,?_,Bank.combine L G,fun z u v => ?_⟩
  · rw [Bank.count_join]
    exact Nat.add_le_add l g
  · exact f z (Bank.joined u ((Bank.left ..).trans v)) ((Bank.right ..).trans v)
end Can
end MIPStar.GapFormal.HalfGap.Chip
end

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Chip
open Finset ScalePrice
open ScalePrice.Feed (Width)
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F X Y I J : Type} [Field F]
variable {a b c : Bank F X} {f g : X → F}
variable {m n : ℕ} {P Q : Bank F X → Prop}

namespace Can

/-- Build two outputs in parallel with a common input (sec:packing). -/
lemma pair (h : Can a m P) (k : Can a n Q) : Can a (m+n) (fun b => P b ∧ Q b) := by
  obtain ⟨b,r,l,L,t⟩ := h
  obtain ⟨c,s,g,G,f⟩ := k
  refine ⟨b.join c,r.parallel s,?_,Bank.combine L G,fun z u v =>
    ⟨t z u ((Bank.left ..).trans v),f z u ((Bank.right ..).trans v)⟩⟩
  rw [Bank.count_join]
  exact Nat.add_le_add l g
variable [Fintype I] {R : I → Bank F X → Prop}

/-- Combine indexed builds with their individual cell budgets (sec:packing). -/
lemma all {p : I → ℕ} (h : ∀ i, Can a (p i) (R i)) :
    Can a (∑ i, p i) (fun b => ∀ i, R i b) := by
  choose d hd k K t using h
  refine ⟨family d,Pins.all d hd,?_,fun x i => K i.1 x i.2,
    fun b u v i => t i b u ((included d i).trans v)⟩
  rw [count_family]
  exact sum_le_sum fun i _ => k i

/-- Combine equal-cost builds using the size of the index type (sec:packing). -/
lemma each (h : ∀ i, Can a n (R i)) :
    Can a (Fintype.card I * n) (fun b => ∀ i, R i b) := by
  simpa only [sum_const,card_univ,smul_eq_mul] using all (p:=fun _ => n) h

end Can
end MIPStar.GapFormal.HalfGap.Chip
end
