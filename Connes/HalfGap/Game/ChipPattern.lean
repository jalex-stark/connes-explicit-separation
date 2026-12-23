import Connes.HalfGap.Base
import Connes.HalfGap.Game.ChipProducts
import Connes.HalfGap.Game.ChipRow
import Connes.HalfGap.Lemmas.FlagBounds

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
variable [CharP F 2] [Fintype F] (r : First.Root F)
open First (Bit)
open Feed (Bits)
variable {n : ℕ}

omit [Fintype F] [CharP F 2] in
/-- Factor a pattern selector into its leading bit selector and a suffix (sec:packing). -/
lemma pattern_cons (u : Bits (n+1)) (y : Fin (n+1) → F) :
    First.pattern u y = First.gate (u 0) (y 0) * First.pattern (Fin.tail u) (Fin.tail y) := by
  rw [First.pattern,Fin.prod_univ_succ]
  rfl

omit [Fintype F] [CharP F 2] in
/-- Compute either linear bit selector from the given field expression (sec:packing). -/
lemma Seen.gate (h : Seen a f) (i : ScalePrice.First.Bit) : Seen a (fun x => First.gate i (f x)) := by
  by_cases k : i = 0
  · simp only [First.gate,k,if_true]
    exact (const _).add h
  simpa only [First.gate,if_neg k] using h

omit [Fintype F] [CharP F 2] in
/-- Compute both child selectors using one product and a subtraction (sec:packing). -/
lemma Seen.children (h : Seen a g) (k : Seen a (fun x => f x * g x)) (t : ScalePrice.First.Bit) :
    Seen a (fun x => First.gate t (f x) * g x) := by
  by_cases e : t = 0
  · simp only [First.gate,e,if_true,add_mul,one_mul]
    exact h.add k
  simpa only [First.gate,if_neg e] using k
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
variable [CharP F 2] [Fintype F] (r : First.Root F)
open First (Bit)
open Feed (Bits)
variable {n : ℕ}

/-- Require all bit-pattern selectors to be available as field expressions (sec:packing). -/
def Patterns (a : Bank F X) (z : X → Fin n → F) :=
  ∀ u, Seen a (fun x => First.pattern u (z x))

/-- One pair per multiplication in either case (sec:packing). -/
def Rate (p : ℕ) (_z : X → Fin n → F) := p = 1

omit [Fintype F] [CharP F 2] in
omit [Field F] in
/-- The same product cost applies to every suffix (sec:packing). -/
lemma Rate.tail {p : ℕ} {z : X → Fin (n+1) → F} (h : Rate p z) :
    Rate p (fun x => Fin.tail (z x)) :=
  h
variable {z : X → Fin (n+1) → F} {p : ℕ}

include r in
omit [CharP F 2] [Fintype F] in
/-- Extend each suffix selector to both children with one multiplication (sec:packing). -/
lemma expand (e : Rate p z) (h : Seen a (fun x => z x 0))
    (k : Patterns a (fun x => Fin.tail (z x))) :
    Can a (Fintype.card (Bits n) * p) (fun b => Patterns b z) := by
  let GapFormal.part (u : Bits n) (x : X) := First.pattern u (Fin.tail (z x))
  have g (u : Bits n) : Can a p (fun b => Seen b (fun x => z x 0 * GapFormal.part u x)) := by
    rw [show p = 1 from e]
    exact h.mul r (k u)
  refine (Can.each (R:=fun u b => Seen b (fun x => z x 0 * GapFormal.part u x)) g).map ?_
  intro b hb w u
  simp only [pattern_cons u]
  exact ((k (Fin.tail u)).mono hb).children (w (Fin.tail u)) _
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
variable [CharP F 2] [Fintype F] (r : First.Root F)
open First (Bit)
open Feed (Bits)
variable {n : ℕ}

/-- Count length n binary words (sec:packing). -/
lemma card_bits (n : ℕ) : Fintype.card (Bits n) = 2^n := by
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]

/-- Add one level of binary indicators to the First.pattern count (sec:packing). -/
private lemma count (n p : ℕ) :
    (2^(n+1)-2)*p + Fintype.card (Bits (n+1)) * p = (2^(n+2)-2)*p := by
  rw [card_bits,← add_mul]
  congr 1
  have : 0 < 2^n := by positivity
  rw [pow_succ 2 (n+1),pow_succ 2 n]
  omega

include r in
/-- Compute all pattern selectors with the shared suffix construction (sec:packing). -/
theorem patterns {p : ℕ} {z : X → Fin (n+1) → F} (e : Rate p z)
    (h : ∀ i, Seen a (fun x => z x i)) :
    Can a ((2^(n+1)-2)*p) (fun b => Patterns b z) := by
  induction n with
  | zero =>
    rw [show (2^(0+1)-2)*p = 0 by simp]
    refine Can.pure fun b l u => ?_
    exact (((h 0).mono l).gate (u 0)).congr fun x =>
      (Fin.prod_univ_one (fun i => First.gate (u i) (z x i))).symm
  | succ n ih =>
    rw [← count n p]
    exact (ih e.tail (fun i => h i.succ)).seq fun b k w =>
      expand r e ((h 0).mono k) w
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

/-- Free access to any field-valued table indexed by this signal (sec:packing). -/
def Lookup (a : Bank F X) (u : X → I) := ∀ p : I → F, Seen a (fun x => p (u x))

namespace Lookup
variable {a b c : Bank F X} {f g : X → F}
variable {u : X → I} {v : X → J}

/-- Preserve lookup access after enlarging the bank (sec:packing). -/
lemma mono (h : Lookup a u) (k : a ≤ b) : Lookup b u :=
  fun p => (h p).mono k

/-- Postprocess an available lookup by any fixed function (sec:packing). -/
lemma map (h : Lookup a u) (p : I → J) : Lookup a (fun x => p (u x)) :=
  fun g => h (g ∘ p)

/-- Transfer lookup access by pointwise equality (sec:packing). -/
lemma congr (h : Lookup a u) {w : X → I} (k : ∀ x, u x = w x) : Lookup a w :=
  funext k ▸ h

/-- Constant lookup values need no additional cells (sec:packing). -/
lemma const (i : I) : Lookup a (fun _ => i) := fun _ => Seen.const _

/-- Construct a lookup from the individual equality indicators (sec:packing). -/
lemma indicators [Fintype I] [DecidableEq I]
    (h : ∀ i, Seen a (fun x => if i = u x then 1 else 0)) : Lookup a u := by
  intro p
  refine (Seen.sum (u:=fun i x => p i * (if i = u x then 1 else 0))
    (fun i => (h i).scale (p i))).congr ?_
  intro x
  simp

/-- Use one binary indicator to provide arbitrary Boolean lookups (sec:packing). -/
lemma bool {w : X → Bool} (h : Seen a (fun x => if w x then 1 else 0)) : Lookup a w := by
  intro p
  refine ((Seen.const (p false)).add (h.scale (p true - p false))).congr ?_
  intro x
  cases w x <;> simp
end Lookup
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
variable {u : X → I} {v : X → J}
variable [Fintype I] [Fintype J] [CharP F 2] (r : First.Root F)

include r in
omit [CharP F 2] in
/-- Multiply the two class indicators for each joint lookup value (sec:packing). -/
lemma Lookup.pair (h : Lookup a u) (k : Lookup a v) :
    Can a (Fintype.card I * Fintype.card J) (fun b => Lookup b (fun x => (u x,v x))) := by
  let t (p : I × J) (x : X) : F := if p = (u x,v x) then 1 else 0
  have step (p : I × J) : Can a 1 (fun b => Seen b (t p)) := by
    let l (i : I) : F := if p.1 = i then 1 else 0
    let d (j : J) : F := if p.2 = j then 1 else 0
    have g := (h l).bitMul r (k d) (by intro x; unfold l; split <;> simp)
      (by intro x; unfold d; split <;> simp)
    refine g.map fun _ _ w => w.congr fun x => ?_
    simp only [t,l,d,Prod.ext_iff]
    by_cases e : p.1 = u x <;> by_cases f : p.2 = v x <;> simp [e,f]
  have s := Can.each (R:=fun p b => Seen b (t p)) step
  rw [Fintype.card_prod,mul_one] at s
  exact s.map fun _ _ t => Lookup.indicators t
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
open First (Bit Frame Root binary)
open ScalePrice.Feed (Bits)
variable [Algebra (ZMod 2) F] {e : Frame F}
local notation "↑₂" => (algebraMap (ZMod 2) F)

/-- Require access to every binary basis coordinate of a field expression (sec:packing). -/
def Unpacked (e : Frame F) (a : Bank F X) (f : X → F) :=
  ∀ i, Seen a (fun x => ↑₂ (e.equivFun (f x) i))

namespace Unpacked

/-- Binary coordinates remain accessible after enlargement (sec:packing). -/
lemma mono (h : Unpacked e a f) (l : a ≤ b) : Unpacked e b f :=
  fun i => (h i).mono l

/-- Evaluate a field endomorphism from the binary coordinates (sec:packing). -/
lemma raised (h : Unpacked e a f) (m : F →+* F) :
    Seen a (fun x => m (f x)) := by
  have k (b : ScalePrice.First.Bit) : m (↑₂ b) = ↑₂ b := by
    rcases binary b with h|h <;> simp [h]
  refine (Seen.sum (u:=fun i x => m (e i) * ↑₂ (e.equivFun (f x) i))
    (fun i => (h i).scale _)).congr fun x => ?_
  conv_rhs => rw [← e.equivFun.symm_apply_apply (f x)]
  rw [Module.Basis.equivFun_symm_apply,map_sum]
  exact sum_congr rfl fun i _ => by rw [Algebra.smul_def,map_mul,k,mul_comm]

/-- Reconstruct the field expression from its binary coordinates (sec:packing). -/
lemma seen (h : Unpacked e a f) : Seen a f := h.raised (RingHom.id _)
end Unpacked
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
open First (Bit Frame Root binary)
open ScalePrice.Feed (Bits)
variable [Algebra (ZMod 2) F] {e : Frame F}
local notation "↑₂" => (algebraMap (ZMod 2) F)
variable [Fintype F] [CharP F 2] (r : Root F)
open First.Slot (Mode play bit)
open ScalePrice.Feed (switches)

include r in
/-- Tabulate all patterns on a selected collection of basis bits (sec:packing). -/
lemma Unpacked.table (h : Unpacked e a f) {n : ℕ} (j : Fin (n+1) → Fin 18) :
    Can a (2^(n+1)-2) (fun b => Lookup b (fun x i => e.equivFun (f x) (j i))) := by
  let y (x : X) (i : Fin (n+1)) := e.equivFun (f x) (j i)
  let z (x : X) (i : Fin (n+1)) := ↑₂ (y x i)
  have k : Rate 1 z := rfl
  have u := patterns r k (a:=a) (fun i => h (j i))
  rw [mul_one] at u
  refine u.map fun b _ v => Lookup.indicators fun i => (v i).congr ?_
  intro x
  exact First.pattern_exact i (y x)

include r in
/-- Read the flag lookup without an extra cell (sec:packing). -/
lemma Unpacked.flag (h : Unpacked e a f) :
    Can a 0 (fun b => Lookup b (fun x => bit (switches e) (f x))) := by
  refine (h.table r (n:=0) (fun i => ScalePrice.Feed.partitionBits 1 17 rfl (.inl i))).map ?_
  exact fun _ _ u => u.map ScalePrice.Feed.code1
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
open First (Bit Frame Root binary)
open Feed (Bits)
variable [Algebra (ZMod 2) F] {e : Frame F}
local notation "↑₂" => (algebraMap (ZMod 2) F)

namespace Input

/-- An idempotent field element is exactly an embedded binary value (sec:packed). -/
lemma idempotent (x : F) : x^2-x = 0 ↔ ∃ b : ScalePrice.First.Bit, x = ↑₂ b := by
  rw [pow_two,← mul_sub_one,mul_eq_zero,sub_eq_zero]
  constructor
  · rintro (rfl|rfl)
    · exact ⟨0,(map_zero _).symm⟩
    · exact ⟨1,(map_one _).symm⟩
  rintro ⟨b,rfl⟩
  rcases binary b with k|k <;> simp [k]

/-- Store each bit of a field input in a separate cell (sec:packed). -/
def bits (e : Frame F) : Input F F 18 where
  bank := singles (fun x i => ↑₂ (e.equivFun x i))
  count := (Fintype.card_fin 18).le
  single _ _ _ := rfl
  legal := by
    let t : Rules F (Fin 18) (Fin 18) := {
      err := fun i j z => (if j = 0 then z i 0 ^2 else z i j) - z i 0
      safe := by
        intro i j
        by_cases h : j = 0
        · simp only [h,if_true]
          exact (Formula.sq i 0).sub (Formula.read i 0)
        · simp only [if_neg h]
          exact (Formula.read i j).sub (Formula.read i 0) }
    refine ⟨t,fun z => ?_⟩
    constructor
    · intro h
      choose b k using fun i => (idempotent (z i 0)).mp (h i 0)
      refine ⟨e.equivFun.symm b,funext fun i => funext fun j => ?_⟩
      change z i j = ↑₂ (e.equivFun _ i)
      rw [LinearEquiv.apply_symm_apply,← k]
      by_cases u : j = 0
      · rw [u]
      exact sub_eq_zero.mp (by simpa only [t,if_neg u] using h i j)
    · rintro ⟨x,rfl⟩ i j
      by_cases u : j = 0
      · subst j
        exact (idempotent _).mpr ⟨e.equivFun x i,rfl⟩
      simp [t,u,singles]

/-- The binary layout exposes every basis coordinate (sec:packed). -/
lemma unpacked (h : (bits e).Has a f) : Unpacked e a f :=
  fun i => (Seen.read ((bits e).bank.pull f) i).mono h
end Input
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

namespace Input
variable {m n : ℕ} {A B : Type} (l : Input F A m) (r : Input F B n)
    {a b : Bank F X} {u : X → A} {v : X → B}
variable [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]

/-- Require all linear observations of the input to be available (sec:packed). -/
def Full := View l.bank id
variable {l r}

/-- Read an available input value through its full layout (sec:packed). -/
lemma Full.get (k : l.Full) (h : l.Has a u) : View a u := (View.pull k u).mono h

/-- Products of full layouts are full (sec:packed). -/
lemma Full.prod (k : l.Full) (t : r.Full) : (l.prod r).Full :=
  (k.get (l.prod r).has.fst).pair (t.get (l.prod r).has.snd)

/-- Repeating a full layout preserves all linear observations (sec:packed). -/
lemma Full.vec [Fintype I] (k : l.Full) : (Input.vec I l).Full := by
  unfold Full
  exact View.array (fun i => k.get (vec_at l (Input.vec I l).has i))

/-- Unrestricted coordinate arrays have full access (sec:packed). -/
lemma full_free (I : Type) [Fintype I] : (free (F:=F) I).Full :=
  View.bank (free (F:=F) I).bank

/-- The linear field coordinate layout is full (sec:packed). -/
lemma full_fields [Fintype F] [Fintype A] (h : Width F A m) : (fields h).Full :=
  view h (fields h).has

/-- The binary coordinate layout is full (sec:packed). -/
lemma full_bits [Algebra (ZMod 2) F] (e : First.Frame F) : (bits e).Full :=
  (unpacked (bits e).has).seen.view

end Input
end MIPStar.GapFormal.HalfGap.Chip
end

/-! Three shapes of record blocks and their cell, pair and four-cell counts. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Chip
open Finset ScalePrice
open ScalePrice.Feed (Width)
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F X Y I J : Type} [Field F]

inductive Shape
  | one | two | four
  deriving Fintype, DecidableEq

def weight : Shape → ℕ
  | .one => 1
  | .two => 2
  | .four => 4

def doubles : Shape → ℕ
  | .one => 0
  | .two => 1
  | .four => 2

def squares : Shape → ℕ
  | .four => 1
  | _ => 0

def Proper (k : Shape) (z : Chunk F) : Prop :=
  match k with
  | .one => ∀ j, z j = z 0
  | .two => ∀ j, j ≠ 1 → z j = z 0
  | .four => True

def Room (a : Bank F X) (n p q : ℕ) :=
  ∃ g : a.I → Shape, (∀ x i, Proper (g i) (a.val x i)) ∧
    (∑ i, weight (g i)) ≤ n ∧ (∑ i, doubles (g i)) ≤ p ∧ (∑ i, squares (g i)) ≤ q

namespace Room
variable {a b : Bank F X} {n p q m s t : ℕ}

omit [Field F] in
lemma more (h : Room a n p q) (l : n ≤ m) (d : p ≤ s) (u : q ≤ t) : Room a m s t := by
  obtain ⟨g,k,r,z,w⟩ := h
  exact ⟨g,k,r.trans l,z.trans d,w.trans u⟩

omit [Field F] in
lemma join (h : Room a n p q) (k : Room b m s t) : Room (a.join b) (n+m) (p+s) (q+t) := by
  obtain ⟨f,h,l,r,w⟩ := h
  obtain ⟨g,k,d,u,v⟩ := k
  refine ⟨Sum.elim f g,?_,?_,?_,?_⟩
  · rintro x (i|j)
    · exact h x i
    · exact k x j
  all_goals simp only [Bank.join,Fintype.sum_sum_type]
  · exact Nat.add_le_add l d
  · exact Nat.add_le_add r u
  · exact Nat.add_le_add w v

omit [Field F] in
lemma pull (h : Room a n p q) (f : Y → X) : Room (a.pull f) n p q := by
  obtain ⟨g,k,h⟩ := h
  exact ⟨g,fun x => k (f x),h⟩

omit [Field F] in
lemma one (h : a.Single) (k : a.count ≤ n) : Room a n 0 0 := by
  refine ⟨fun _ => .one,h,?_,?_,?_⟩
  · simpa [weight] using k
  · simp [doubles]
  · simp [squares]

omit [Field F] in
lemma two (h : a.Twin) (k : a.count ≤ p) : Room a (p*2) p 0 := by
  refine ⟨fun _ => .two,h,?_,?_,?_⟩
  · simpa [weight] using Nat.mul_le_mul_right 2 k
  · simpa [doubles] using k
  · simp [squares]

omit [Field F] in
lemma four (k : a.count ≤ q) : Room a (q*4) (q*2) q := by
  refine ⟨fun _ => .four,fun _ _ => trivial,?_,?_,?_⟩
  · simpa [weight] using Nat.mul_le_mul_right 4 k
  · simpa [doubles] using Nat.mul_le_mul_right 2 k
  · simpa [squares] using k
end Room
end MIPStar.GapFormal.HalfGap.Chip
end

/-! Legal records with three capacity bounds. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Chip
open Finset ScalePrice
open ScalePrice.Feed (Width)
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F X Y I J : Type} [Field F]

structure Parcel (F X : Type) [Field F] (n p q : ℕ) where
  bank : Bank F X
  legal : Legal bank
  room : Room bank n p q
variable {a : Bank F X} {n m p s q t : ℕ} {A B : Type}

def Input.parcel (l : Input F X n) : Parcel F X n 0 0 :=
  ⟨l.bank,l.legal,Room.one l.single l.count⟩

namespace Parcel
variable (l : Parcel F A n p q) (r : Parcel F B m s t)

def Has (a : Bank F X) (u : X → A) := l.bank.pull u ≤ a

lemma has : l.Has l.bank id := le_rfl

def project (f : X → A) (h : Function.Surjective f) (k : n ≤ m) (g : p ≤ s) (j : q ≤ t) :
    Parcel F X m s t :=
  ⟨l.bank.pull f,l.legal.pull f h,(l.room.pull f).more k g j⟩

def prod : Parcel F (A × B) (n+m) (p+s) (q+t) where
  bank := (l.bank.pull Prod.fst).join (r.bank.pull Prod.snd)
  room := (l.room.pull Prod.fst).join (r.room.pull Prod.snd)
  legal := by
    obtain ⟨p,h⟩ := l.legal
    obtain ⟨q,k⟩ := r.legal
    refine ⟨(p.move Sum.inl).both (q.move Sum.inr),fun z => ?_⟩
    rw [Rules.both_iff]
    change p.Holds (z ∘ Sum.inl) ∧ q.Holds (z ∘ Sum.inr) ↔ _
    rw [h,k]
    constructor
    · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
      exact ⟨(x,y),(joined_iff ..).mpr ⟨hx,hy⟩⟩
    · rintro ⟨x,rfl⟩
      exact ⟨⟨x.1,rfl⟩,⟨x.2,rfl⟩⟩
variable {l r}

/-- Recover the first input layout from a pair (sec:packing). -/
lemma Has.fst {w : X → A × B} (h : (l.prod r).Has a w) :
    l.Has a (fun x => (w x).1) :=
  le_trans (show l.bank.pull (fun x => (w x).1) ≤ (l.prod r).bank.pull w from
    ⟨Sum.inl,fun _ => rfl⟩) h

/-- Recover the second input layout from a pair (sec:packing). -/
lemma Has.snd {w : X → A × B} (h : (l.prod r).Has a w) :
    r.Has a (fun x => (w x).2) :=
  le_trans (show r.bank.pull (fun x => (w x).2) ≤ (l.prod r).bank.pull w from
    ⟨Sum.inr,fun _ => rfl⟩) h
end Parcel

lemma Can.place {P : Bank F X → Prop} (h : Can a t P) (k : Legal a) (v : Room a n p q) :
    ∃ l : Parcel F X (n+t*2) (p+t) q, a ≤ l.bank ∧ P l.bank := by
  obtain ⟨b,h,j,m,u⟩ := h
  exact ⟨⟨a.join b,k.extend h,v.join (Room.two m j)⟩,Bank.left ..,u _ (Bank.left ..)
    (Bank.right ..)⟩
end MIPStar.GapFormal.HalfGap.Chip
end

/-! All cell and pair charges add across positions and slots. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Chip
open Finset ScalePrice
open ScalePrice.Feed (Width)
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F X Y I J : Type} [Field F]
variable {a : Bank F X} {A : Type} [Fintype I]
variable {n p q : I → ℕ} (d : ∀ i, Parcel F A (n i) (p i) (q i))

omit [Field F] in
lemma Room.all {c : I → Bank F X} (h : ∀ i, Room (c i) (n i) (p i) (q i)) :
    Room (family c) (∑ i, n i) (∑ i, p i) (∑ i, q i) := by
  choose g k r s t using h
  refine ⟨fun i => g i.1 i.2,fun x i => k i.1 x i.2,?_,?_,?_⟩
  all_goals simp only [family,Fintype.sum_sigma]
  · exact sum_le_sum fun i _ => r i
  · exact sum_le_sum fun i _ => s i
  · exact sum_le_sum fun i _ => t i

namespace Parcel

def array : Parcel F (I → A) (∑ i, n i) (∑ i, p i) (∑ i, q i) where
  bank := family fun i => (d i).bank.pull (fun x => x i)
  room := Room.all fun i => (d i).room.pull _
  legal := by
    choose r h using fun i => (d i).legal
    let e (i : I) : (d i).bank.I → Σ k, (d k).bank.I := fun j => ⟨i,j⟩
    refine ⟨Rules.all (fun i => (r i).move (e i)),fun z => ?_⟩
    rw [Rules.all_iff]
    change (∀ i, (r i).Holds (z ∘ e i)) ↔ _
    simp_rw [h]
    constructor
    · intro k
      choose x t using k
      exact ⟨x,funext fun j => congrFun (t j.1) j.2⟩
    · rintro ⟨x,rfl⟩ i
      exact ⟨x i,rfl⟩

/-- Read an individual layout from the combined array (sec:packing). -/
lemma array_at {w : X → I → A} (h : (array d).Has a w) (i : I) :
    (d i).Has a (fun x => w x i) := by
  apply le_trans _ h
  exact ⟨fun j => (⟨i,j⟩ : Σ k, (d k).bank.I),fun _ => rfl⟩
variable {u v w : ℕ}

def vec (I : Type) [Fintype I] (l : Parcel F A u v w) :
    Parcel F (I → A) (Fintype.card I * u) (Fintype.card I * v) (Fintype.card I * w) :=
  { array (n:=fun _ : I => u) (p:=fun _ => v) (q:=fun _ => w) (fun _ => l) with
    room := by simpa only [sum_const,card_univ,smul_eq_mul] using
      (array (n:=fun _ : I => u) (p:=fun _ => v) (q:=fun _ => w) (fun _ => l)).room }

lemma vec_at (l : Parcel F A u v w) {z : X → I → A} (h : (vec I l).Has a z) (i : I) :
    l.Has a (fun x => z x i) := array_at (fun _ : I => l) h i

end Parcel
end MIPStar.GapFormal.HalfGap.Chip
end
