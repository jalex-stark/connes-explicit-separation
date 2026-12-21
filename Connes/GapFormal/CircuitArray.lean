import Connes.GapFormal.FeedResult

/-! costcircuit.tex. Pilot and type aliases on actual field coordinates (sec:packing). -/
noncomputable section

namespace MIPStar.GapFormal.ScalePrice.Feed
open Connes.Dinur Connes.Dinur.Bridge BridgeJoin
open Signal (Draw)
open First First.Arc First.Stage First.Slot
open Wide (V Answer Lines through)
open Incidence (Pairing Design)
open Sampler (Plan)
open Finset
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
local notation "U" => Draw.uniform

section

/-- Binary vectors of specified length. -/
abbrev Bits (n : ℕ) := Fin n → Bit

/-- Partition the coordinate indices into two consecutive groups. -/
def partitionBits (m n : ℕ) (g : m+n = 18) : Fin m ⊕ Fin n ≃ Fin 18 :=
  finSumFinEquiv.trans (finCongr g)

variable {F : Type} [Field F] [Algebra (ZMod 2) F] (e : Frame F)

/-- Read a bit vector as the two groups of bits. -/
def parts (m n : ℕ) (g : m+n = 18) : F ≃ Bits m × Bits n :=
  (e.equivFun.toEquiv.trans (Equiv.arrowCongr (partitionBits m n g).symm (Equiv.refl _))).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

/-- Name every pilot code by an eleven-bit word. -/
def code11 : Bits 11 ≃ First.Slot.Codes :=
  Fintype.equivOfCardEq (by simp [Bits,Bit,ZMod.card])

/-- Identify a single binary digit with a Boolean flag. -/
def code1 : Bits 1 ≃ Bool := Fintype.equivOfCardEq (by simp [Bits,Bit,ZMod.card])

/-- Use the binary basis to split pilot and flag entries. -/
def switches : Control F where
  pilot := (parts e 11 7 rfl).trans (Equiv.prodCongr code11
    (Fintype.equivOfCardEq (by simp [Bits,Bit,Extra,ZMod.card])))
  flag := (parts e 1 17 rfl).trans (Equiv.prodCongr code1
    (Fintype.equivOfCardEq (by simp [Bits,Bit,High,ZMod.card])))

/-- Recover the selected mode using the first eleven bits. -/
lemma play_at (x : F) : play (switches e) x =
    kind (code11 (fun i => e.equivFun x (partitionBits 11 7 rfl (.inl i)))) := rfl

/-- Recover the selected flag from its one designated bit. -/
lemma bit_at (x : F) : bit (switches e) x =
    code1 (fun i => e.equivFun x (partitionBits 1 17 rfl (.inl i))) := rfl

end

/-! costpacked.tex. Supply the game with coordinate-based controls. -/
set_option maxRecDepth 2048

variable {F K : Type} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
    [Field K] [Fintype K]

/-- Choose the game data with the coordinate-based control maps (sec:packed). -/
lemma equip (q : Fintype.card F = 2^18) (h : Second.Names K) :
    ∃ w : Front F K, w.d = switches w.e := by
  obtain ⟨r⟩ := First.root q
  obtain ⟨c⟩ := First.checks
  obtain ⟨G⟩ := Design.available (V:=Board F) q Width.board
  let p := Pairing.ofBasis (Module.finBasis F (Board F))
  exact ⟨⟨r,First.frame q,c,switches (First.frame q),G,p,h⟩,rfl⟩

/-- Supply both required finite fields and all data of the packed game (sec:packed). -/
theorem exists_front : ∃ (F K : Type) (_ : Field F) (_ : Fintype F)
    (_ : CharP F 2) (_ : Algebra (ZMod 2) F) (_ : Field K) (_ : Fintype K)
    (w : Front F K), w.d = switches w.e := by
  obtain ⟨T,_,_,h⟩ := Second.available
  letI : Fintype (GaloisField 2 18) := Fintype.ofFinite _
  refine ⟨GaloisField 2 18,T,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,equip ?_ (Classical.choice h)⟩
  rw [← Nat.card_eq_fintype_card,GaloisField.card _ _ (by decide)]

end MIPStar.GapFormal.ScalePrice.Feed

/-! Cubic formulas on arbitrary finite arrays of cells (sec:packed). -/
namespace MIPStar.GapFormal.ScalePrice.Circuit
open Finset Lists
open SumTest (Record Cubic)
open Feed (Width)
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {F X Y I J : Type} [Field F]

section

/-- A legal expression must remain cubic under any assignment of the local cells to the final
record. Repeated indices are also allowed. -/
def Formula (f : (I → F) → F) := ∀ p : I → Cell, Cubic (fun v => f (v ∘ p))

namespace Formula
variable {f g : (I → F) → F}

/-- A single cell is a cubic formula. -/
lemma entry (i : I) : Formula (F:=F) (fun v => v i) := fun p => Cubic.entry (p i)

/-- The allowed powers of a cell are cubic formulas. -/
lemma power (i : I) (k : Fin 4) :
    Formula (F:=F) (fun v => v i ^ k.val) := fun p => Cubic.term (p i) k

/-- A constant has a cubic formula. -/
lemma const (c : F) : Formula (I:=I) (fun _ => c) := fun _ => Cubic.const _

/-- Add two cubic formulas. -/
lemma add (a : Formula f) (b : Formula g) : Formula (fun v => f v + g v) :=
  fun p => (a p).add (b p)

/-- Scale a cubic formula by a field constant. -/
lemma scale (c : F) (a : Formula f) : Formula (fun v => c * f v) :=
  fun p => Cubic.scale c (a p)

/-- Subtract cubic formulas. -/
lemma sub (a : Formula f) (b : Formula g) : Formula (fun v => f v - g v) := by
  simpa only [sub_eq_add_neg,neg_one_mul] using a.add (b.scale (-1))

/-- Sum a finite family of cubic formulas. -/
lemma sum [Fintype J] {u : J → (I → F) → F}
    (a : ∀ j, Formula (u j)) : Formula (fun v => ∑ j, u j v) :=
  fun p => Cubic.sum (u:=fun j v => u j (v ∘ p)) fun j => a j p

/-- Read a formula through an arbitrary coordinate map. -/
lemma reindex (a : Formula f) (e : I → J) : Formula (fun v => f (v ∘ e)) :=
  fun p => a (p ∘ e)

end Formula

end

/-! Cells as functions of the raw input (sec:packing). -/
section

/-- Correct values at all cells, before imposing any equations. -/
structure Bank (F X : Type) where
  I : Type
  [finite : Fintype I]
  val : X → I → F

attribute [instance] Bank.finite

namespace Bank
variable (a b : Bank F X)

/-- Number of field cells used by a bank. -/
def count := Fintype.card a.I

/-- Correct values can be read off another bank by reindexing. -/
instance : LE (Bank F X) := ⟨fun u v => ∃ p : u.I → v.I, ∀ x, v.val x ∘ p = u.val x⟩

/-- Order banks by the ability to select every cell of the smaller one. -/
instance : Preorder (Bank F X) where
  le_refl _ := ⟨id,fun _ => rfl⟩
  le_trans _ _ _ h k := by
    obtain ⟨p,hp⟩ := h
    obtain ⟨q,hq⟩ := k
    exact ⟨q ∘ p,fun x => by rw [← Function.comp_assoc,hq,hp]⟩

/-- Store two banks on disjoint sets of indices. -/
def join : Bank F X where
  I := a.I ⊕ b.I
  val x := Sum.elim (a.val x) (b.val x)

omit [Field F] in
/-- Select the first bank from a joined bank. -/
lemma left : a ≤ a.join b := ⟨Sum.inl,fun _ => rfl⟩
omit [Field F] in
/-- Select the second bank from a joined bank. -/
lemma right : b ≤ a.join b := ⟨Sum.inr,fun _ => rfl⟩

omit [Field F] in
/-- A bank containing both families also contains their join. -/
lemma joined {a b c : Bank F X} (k : a ≤ c) (l : b ≤ c) : a.join b ≤ c := by
  obtain ⟨p,hp⟩ := k
  obtain ⟨q,hq⟩ := l
  refine ⟨Sum.elim p q,fun x => ?_⟩
  funext i
  cases i with
  | inl i => exact congrFun (hp x) i
  | inr i => exact congrFun (hq x) i

omit [Field F] in
/-- Joining banks adds their cell counts. -/
lemma count_join : (a.join b).count = a.count + b.count :=
  Fintype.card_sum

end Bank

end

/-! Affine operations on computed expressions (sec:packing). -/
section

/-- A scalar readable by a cubic formula on the correct record. -/
def Seen (a : Bank F X) (f : X → F) := ∃ r : (a.I → F) → F, Formula r ∧ ∀ x, r (a.val x) = f x

namespace Seen
variable {a b c : Bank F X} {f g : X → F}

/-- Read a stored cell as a cubic expression. -/
lemma read (a : Bank F X) (i : a.I) : Seen a (fun x => a.val x i) :=
  ⟨_,Formula.entry i,fun _ => rfl⟩

/-- Read an allowed power of a stored cell. -/
lemma power (a : Bank F X) (i : a.I) (k : Fin 4) :
    Seen a (fun x => a.val x i ^ k.val) :=
  ⟨_,Formula.power i k,fun _ => rfl⟩

/-- Represent a constant without adding cells. -/
lemma const (r : F) : Seen a (fun _ => r) := ⟨_,Formula.const r,fun _ => rfl⟩

/-- Transfer a computed expression along pointwise equality. -/
lemma congr (h : Seen a f) (k : ∀ x, f x = g x) : Seen a g := funext k ▸ h

/-- Reuse a computed expression after enlarging the bank. -/
lemma mono (h : Seen a f) (k : a ≤ b) : Seen b f := by
  obtain ⟨p,hp⟩ := k
  obtain ⟨r,hr,e⟩ := h
  exact ⟨_,hr.reindex p,fun x => by rw [hp,e]⟩

/-- Add computed field expressions. -/
lemma add (h : Seen a f) (k : Seen a g) : Seen a (fun x => f x + g x) := by
  obtain ⟨r,hr,e⟩ := h
  obtain ⟨t,ht,d⟩ := k
  exact ⟨_,hr.add ht,fun x => by rw [e,d]⟩

/-- Subtract computed field expressions. -/
lemma sub (h : Seen a f) (k : Seen a g) : Seen a (fun x => f x - g x) := by
  obtain ⟨r,hr,e⟩ := h
  obtain ⟨t,ht,d⟩ := k
  exact ⟨_,hr.sub ht,fun x => by rw [e,d]⟩

/-- Multiply a computed field expression by a constant. -/
lemma scale (r : F) (h : Seen a f) : Seen a (fun x => r * f x) := by
  obtain ⟨u,h,e⟩ := h
  exact ⟨_,h.scale _,fun x => by rw [e]⟩

/-- Compute a finite sum of available expressions. -/
lemma sum [Fintype I] {u : I → X → F} (h : ∀ i, Seen a (u i)) :
    Seen a (fun x => ∑ i, u i x) := by
  choose r hr e using h
  exact ⟨_,Formula.sum hr,fun x => by simp only [e]⟩

end Seen

end

/-! Vector expressions and arbitrary linear changes of coordinates (sec:packing). -/
section

/-- Every linear observation of the vector has a cubic expression. -/
def View (a : Bank F X) {A : Type} [AddCommGroup A] [Module F A] (u : X → A) :=
  ∀ l : A →ₗ[F] F, Seen a (fun x => l (u x))

variable {a b c : Bank F X} {f g : X → F}
variable {A B C : Type} [AddCommGroup A] [Module F A]
    [AddCommGroup B] [Module F B] [AddCommGroup C] [Module F C]
    {u v : X → A} {w : X → B}

/-- A scalar expression provides every linear observation of its value. -/
lemma Seen.view (h : Seen a f) : View a f := by
  intro l
  refine (h.scale (l 1)).congr fun x => ?_
  rw [mul_comm,← smul_eq_mul,← map_smul,smul_eq_mul,mul_one]

namespace View

/-- Use the identity observation to recover a scalar expression. -/
lemma seen (h : View a f) : Seen a f := h LinearMap.id

/-- A constant vector is available in every bank. -/
lemma const (u : A) : View a (fun _ => u) := fun _ => Seen.const _

/-- Retain the vector observations in a larger bank. -/
lemma mono (h : View a u) (k : a ≤ b) : View b u := fun l => (h l).mono k

/-- Transport the available observations by pointwise equality. -/
lemma congr (h : View a u) (e : ∀ x, u x = v x) : View a v := funext e ▸ h

/-- Apply any fixed linear map to an available vector. -/
lemma linear (h : View a u) (p : A →ₗ[F] B) : View a (fun x => p (u x)) :=
  fun l => h (l.comp p)

/-- Add vectors without extra cells. -/
lemma add (h : View a u) (k : View a v) : View a (fun x => u x + v x) :=
  fun l => ((h l).add (k l)).congr fun _ => (map_add ..).symm

/-- Subtract vectors without extra cells. -/
lemma sub (h : View a u) (k : View a v) : View a (fun x => u x - v x) :=
  fun l => ((h l).sub (k l)).congr fun _ => (map_sub ..).symm

/-- Read the first component of an available pair. -/
lemma fst {p : X → A × B} (h : View a p) : View a (fun x => (p x).1) :=
  h.linear (LinearMap.fst ..)

/-- Read the second component of an available pair. -/
lemma snd {p : X → A × B} (h : View a p) : View a (fun x => (p x).2) :=
  h.linear (LinearMap.snd ..)

/-- Combine two available vectors into a pair. -/
lemma pair (h : View a u) (k : View a w) : View a (fun x => (u x,w x)) := by
  intro l
  refine ((h (l.comp (LinearMap.inl ..))).add (k (l.comp (LinearMap.inr ..)))).congr ?_
  intro x
  simp only [LinearMap.comp_apply,← map_add,LinearMap.inl_apply,LinearMap.inr_apply,
    Prod.mk_add_mk,add_zero,zero_add]

end View

end

/-! Affine access to indexed data (sec:packing). -/
variable {a b c : Bank F X} {f g : X → F}
variable {A B C : Type} [AddCommGroup A] [Module F A]
    [AddCommGroup B] [Module F B] [AddCommGroup C] [Module F C]
    {u v : X → A} {w : X → B}

namespace View

/-- Read one entry of an available vector array. -/
lemma atIndex {z : X → I → A} (h : View a z) (i : I) : View a (fun x => z x i) :=
  h.linear (LinearMap.proj i)

/-- Form the sum of available vectors. -/
lemma sum [Fintype I] {z : I → X → A} (h : ∀ i, View a (z i)) :
    View a (fun x => ∑ i, z i x) := by
  intro l
  simp only [map_sum]
  exact Seen.sum (u:=fun i x => l (z i x)) fun i => h i l

/-- Assemble indexed vectors when every component is available. -/
lemma array [Fintype I] {z : X → I → A} (h : ∀ i, View a (fun x => z x i)) :
    View a z := by
  let p i := LinearMap.single F (fun _ : I => A) i
  refine (sum (z:=fun i x => p i (z x i)) (fun i => (h i).linear (p i))).congr fun x => ?_
  exact LinearMap.sum_single_apply (fun _ : I => A) (z x)

/-- Assemble a field vector from scalar expressions. -/
lemma fields [Fintype I] {z : X → I → F} (h : ∀ i, Seen a (fun x => z x i)) :
    View a z := array fun i => (h i).view

/-- A bank exposes its entire stored vector. -/
lemma bank (a : Bank F X) : View a a.val := fields (Seen.read a)

end View

end MIPStar.GapFormal.ScalePrice.Circuit
