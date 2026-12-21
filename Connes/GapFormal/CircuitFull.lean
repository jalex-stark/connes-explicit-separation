import Connes.GapFormal.CircuitInput

/-! costpacked.tex. A word of n fields represented by any linear coordinates (sec:packed). -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Circuit
open Finset Lists
open SumTest (Record Cubic)
open Feed (Width)
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {F X Y I J : Type} [Field F]

section
variable {m n : ℕ} {A B : Type} [Fintype F] [Fintype A] [AddCommGroup A] [Module F A]
    {a : Bank F X} {u : X → A}

/-- Choose linear coordinates using an exact field width. -/
def coords (h : Width F A n) : A ≃ₗ[F] (Fin n → F) := by
  have w : Module.finrank F A = n := by
    have k := Fintype.card_congr (Module.finBasis F A).equivFun.toEquiv
    rw [Fintype.card_fun,Fintype.card_fin] at k
    exact Nat.pow_right_injective (Fintype.one_lt_card_iff_nontrivial.mpr inferInstance)
      (k.symm.trans h)
  exact (Module.finBasisOfFinrankEq F A w).equivFun

namespace Input

/-- Lay out the input in the chosen field coordinates. -/
def fields (h : Width F A n) : Input F A n where
  bank := ⟨Fin n,coords h⟩
  legal := Legal.free (coords h).surjective
  count := (Fintype.card_fin n).le

/-- Recover vector observations from the coordinate layout. -/
lemma view (h : Width F A n) (k : (fields h).Has a u) : View a u := by
  have z : View a (fun x => coords h (u x)) :=
    (View.bank ((fields h).bank.pull u)).mono k
  exact (z.linear (coords h).symm.toLinearMap).congr fun _ => (coords h).symm_apply_apply _

omit [Fintype F] in
/-- Access a physical field coordinate as a stored value. -/
lemma stored [Fintype I] {v : X → I → F} (k : (free I).Has a v) (i : I) :
    Stored a (fun x => v x i) :=
  Stored.mono (a:=((free I).bank.pull v)) ⟨i,fun _ => rfl⟩ k
end Input

end

/-! costcircuit.tex. Two independent inputs with different layouts (sec:packing). -/
namespace Input

variable {m n : ℕ} {A B : Type} (l : Input F A m) (r : Input F B n)
    {a b : Bank F X} {u : X → A} {v : X → B}

section

/-- Combine independent input layouts with additive cell budgets. -/
def prod : Input F (A × B) (m+n) where
  bank := (l.bank.pull Prod.fst).join (r.bank.pull Prod.snd)
  count := (Bank.count_join ..).trans_le (Nat.add_le_add l.count r.count)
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

/-- Recover the first input layout from a pair. -/
lemma Has.fst {w : X → A × B} (h : (l.prod r).Has a w) :
    l.Has a (fun x => (w x).1) :=
  le_trans (show l.bank.pull (fun x => (w x).1) ≤ (l.prod r).bank.pull w from
    ⟨Sum.inl,fun _ => rfl⟩) h

/-- Recover the second input layout from a pair. -/
lemma Has.snd {w : X → A × B} (h : (l.prod r).Has a w) :
    r.Has a (fun x => (w x).2) :=
  le_trans (show r.bank.pull (fun x => (w x).2) ≤ (l.prod r).bank.pull w from
    ⟨Sum.inr,fun _ => rfl⟩) h

/-- Preserve access to an input layout after enlargement. -/
lemma Has.mono (h : l.Has a u) (k : a ≤ b) : l.Has b u := le_trans h k

end

/-! Independent arrays of input records over heterogeneous cell indices (sec:packing). -/
variable [Fintype I] {p : I → ℕ} (d : ∀ i, Input F A (p i))

/-- Combine independent input layouts of possibly different widths. -/
def array : Input F (I → A) (∑ i, p i) where
  bank := family fun i => (d i).bank.pull (fun x => x i)
  count := (count_family _).trans_le (sum_le_sum fun i _ => (d i).count)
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

/-- Read an individual layout from the combined array. -/
lemma array_at {w : X → I → A} (h : (array d).Has a w) (i : I) :
    (d i).Has a (fun x => w x i) := by
  apply le_trans _ h
  exact ⟨fun j => (⟨i,j⟩ : Σ k, (d k).bank.I),fun _ => rfl⟩

/-- Repeat a fixed input layout over a finite index type. -/
def vec (I : Type) [Fintype I] (l : Input F A m) : Input F (I → A) (Fintype.card I * m) :=
  { array (p:=fun _ : I => m) (fun _ => l) with
    count := by simpa only [sum_const,card_univ,smul_eq_mul] using
      (array (p:=fun _ : I => m) (fun _ => l)).count }

/-- Read an individual entry from a repeated input layout. -/
lemma vec_at {w : X → I → A} (h : (vec I l).Has a w) (i : I) :
    l.Has a (fun x => w x i) := array_at (fun _ : I => l) h i

end Input

/-! One raw cell per bit with idempotence as the legality equation (sec:packed). -/
section
variable {a b c : Bank F X} {f g : X → F}
open First (Bit Frame Root binary)
open Feed (Bits)

variable [Algebra (ZMod 2) F] {e : Frame F}
local notation "↑₂" => (algebraMap (ZMod 2) F)

namespace Input

/-- An idempotent field element is exactly an embedded binary value. -/
lemma idempotent (x : F) : x^2-x = 0 ↔ ∃ b : Bit, x = ↑₂ b := by
  rw [pow_two,← mul_sub_one,mul_eq_zero,sub_eq_zero]
  constructor
  · rintro (rfl|rfl)
    · exact ⟨0,(map_zero _).symm⟩
    · exact ⟨1,(map_one _).symm⟩
  rintro ⟨b,rfl⟩
  rcases binary b with k|k <;> simp [k]

/-- Store each bit of a field input in a separate cell. -/
def bits (e : Frame F) : Input F F 18 where
  bank := ⟨Fin 18,fun x i => ↑₂ (e.equivFun x i)⟩
  count := (Fintype.card_fin 18).le
  legal := by
    let t : Rules F (Fin 18) (Fin 18) := {
      err := fun i _ z => z i ^ 2 - z i
      safe := fun i _ => (Formula.power i 2).sub (Formula.entry i) }
    refine ⟨t,fun z => ?_⟩
    constructor
    · intro h
      choose b k using fun i => (idempotent (z i)).mp (h i 0)
      refine ⟨e.equivFun.symm b,funext fun i => ?_⟩
      change z i = ↑₂ (e.equivFun _ i)
      rw [LinearEquiv.apply_symm_apply,k]
    · rintro ⟨x,rfl⟩ i _
      exact (idempotent _).mpr ⟨e.equivFun x i,rfl⟩

/-- The binary layout exposes every basis coordinate. -/
lemma unpacked (h : (bits e).Has a f) : Unpacked e a f :=
  fun i => (Seen.read ((bits e).bank.pull f) i).mono h

end Input
end

/-! Taking the full linear view of a mixed record (sec:packed). -/
namespace Input

variable {m n : ℕ} {A B : Type} (l : Input F A m) (r : Input F B n)
    {a b : Bank F X} {u : X → A} {v : X → B}
variable [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]

/-- Require all linear observations of the input to be available. -/
def Full := View l.bank id

variable {l r}
/-- Read an available input value through its full layout. -/
lemma Full.get (k : l.Full) (h : l.Has a u) : View a u := (View.pull k u).mono h

/-- Products of full layouts are full. -/
lemma Full.prod (k : l.Full) (t : r.Full) : (l.prod r).Full :=
  (k.get (l.prod r).has.fst).pair (t.get (l.prod r).has.snd)

/-- Repeating a full layout preserves all linear observations. -/
lemma Full.vec [Fintype I] (k : l.Full) : (Input.vec I l).Full := by
  unfold Full
  exact View.array (fun i => k.get (vec_at l (Input.vec I l).has i))

/-- Unrestricted coordinate arrays have full access. -/
lemma full_free (I : Type) [Fintype I] : (free (F:=F) I).Full :=
  View.bank _

/-- The linear field coordinate layout is full. -/
lemma full_fields [Fintype F] [Fintype A] (h : Width F A m) : (fields h).Full :=
  view h (fields h).has

/-- The binary coordinate layout is full. -/
lemma full_bits [Algebra (ZMod 2) F] (e : First.Frame F) : (bits e).Full :=
  (unpacked (bits e).has).seen.view

end Input

end MIPStar.GapFormal.ScalePrice.Circuit
