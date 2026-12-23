import Connes.HalfGap.Base
import Connes.HalfGap.Game.ChipRow

/-! A pair of cells makes an arbitrary product or a cube readable. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Chip
open Finset ScalePrice
open ScalePrice.Feed (Width)
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F X Y I J : Type} [Field F]
variable {a b c : Bank F X} {f g : X → F}

def Stored (a : Bank F X) (f : X → F) := ∃ i, ∀ x, a.val x i 0 = f x

omit [Field F] in
lemma Stored.mono (h : Stored a f) (k : a ≤ b) : Stored b f := by
  obtain ⟨i,t⟩ := h
  obtain ⟨p,s⟩ := k
  exact ⟨p i,fun x => (congrFun (congrFun (s x) i) 0).trans (t x)⟩

lemma Stored.seen (h : Stored a f) : Seen a f := by
  obtain ⟨i,t⟩ := h
  exact (Seen.read a i).congr t

lemma Stored.sq (h : Stored a f) : Seen a (fun x => f x ^ 2) := by
  obtain ⟨i,t⟩ := h
  exact (Seen.pair a i 0 0).congr fun x => by rw [t,pow_two]

def two (f g : X → F) : Bank F X where
  I := Unit
  val x _ j := if j = 1 then g x else f x

/-- Both arguments are stored in one block. -/
lemma Seen.mul (_r : First.Root F) (h : Seen a f) (k : Seen a g) :
    Can a 1 (fun b => Seen b (fun x => f x*g x)) := by
  obtain ⟨u,hu,e⟩ := h
  obtain ⟨v,hv,t⟩ := k
  let L (j : Fin 4) := if j = 1 then v else u
  have l (j) : Formula (L j) := by unfold L; split <;> assumption
  let r : Rules F (a.I ⊕ Unit) Unit := {
    err := fun _ j z => z (.inr ()) j - L j (z ∘ Sum.inl)
    safe := fun _ j => (Formula.read _ j).sub ((l j).reindex Sum.inl) }
  refine ⟨two f g,⟨r,fun x z hz => ?_⟩,le_rfl,?_,fun b _ s =>
    (Seen.pair (two f g) () 0 1).mono s⟩
  · have i (j) : L j (z ∘ Sum.inl) = (two f g).val x () j := by
      simp [L,two,hz,ite_apply,e,t]
    constructor
    · intro d
      exact funext fun _ => funext fun j => (sub_eq_zero.mp (d () j)).trans (i j)
    · intro d _ j
      exact sub_eq_zero.mpr ((congrFun (congrFun d ()) j).trans (i j).symm)
  · intro x i j hj
    simp [two,hj]

lemma Seen.products (_r : First.Root F) {u v : I → X → F} [Fintype I]
    (h : ∀ i, Seen a (u i)) (k : ∀ i, Seen a (v i)) :
    Can a (Fintype.card I * 1) (fun b => ∀ i, Seen b (fun x => u i x * v i x)) :=
  Can.each (R:=fun i b => Seen b (fun x => u i x * v i x))
    (fun i => (h i).mul _r (k i))

/-- Store an input and its square in a pair, making the cube readable. -/
lemma Seen.cube (h : Seen a f) :
    Can a 1 (fun b => Seen b (fun x => f x ^ 3)) := by
  obtain ⟨u,hu,e⟩ := h
  let g := fun x => f x ^ 2
  let L (j : Fin 4) (z : a.I ⊕ Unit → Chunk F) :=
    if j = 1 then z (.inr ()) 0 ^2 else u (z ∘ Sum.inl)
  have l (j) : Formula (L j) := by
    by_cases hj : j = 1
    · simp only [L,hj,if_true]; exact Formula.sq _ _
    · simp only [L,if_neg hj]; exact hu.reindex _
  let r : Rules F (a.I ⊕ Unit) Unit := {
    err := fun _ j z => z (.inr ()) j - L j z
    safe := fun _ j => (Formula.read _ j).sub (l j) }
  refine ⟨two f g,⟨r,fun x z hz => ?_⟩,le_rfl,?_,fun b _ s => ?_⟩
  · have i (h : z (.inr ()) 0 = f x) (j) : L j z = (two f g).val x () j := by
      simp [L,two,hz,e,h,g]
    constructor
    · intro d
      have j := sub_eq_zero.mp (d () 0)
      have t : z (.inr ()) 0 = f x := j.trans (by simp [L,hz,e])
      exact funext fun _ => funext fun a => (sub_eq_zero.mp (d () a)).trans (i t a)
    · intro d _ j
      have t : z (.inr ()) 0 = f x := congrFun (congrFun d ()) 0
      exact sub_eq_zero.mpr ((congrFun (congrFun d ()) j).trans (i t j).symm)
  · intro x i j hj
    simp [two,hj]
  · exact ((Seen.pair (two f g) () 1 0).mono s).congr fun x =>
      by simp [two,g,pow_succ]

lemma Seen.bitMul (r : First.Root F) (h : Seen a f) (k : Seen a g)
    (_ : ∀ x, f x ^ 2 = f x) (_ : ∀ x, g x ^ 2 = g x) :
    Can a 1 (fun b => Seen b (fun x => f x*g x)) :=
  h.mul r k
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

namespace Bank
variable (a : Bank F X) (f : Y → X)

/-- Reinterpret a bank along a change of input variables (sec:packing). -/
def pull : Bank F Y where
  I := a.I
  val y := a.val (f y)
end Bank
variable {a b c : Bank F X} {f g : X → F}

/-- A surjective change of variables preserves legality (sec:packing). -/
lemma Legal.pull (h : Legal a) (p : Y → X) (k : Function.Surjective p) :
    Legal (a.pull p) := by
  obtain ⟨r,g⟩ := h
  refine ⟨r,fun z => (g z).trans ?_⟩
  constructor
  · rintro ⟨x,e⟩
    obtain ⟨y,rfl⟩ := k x
    exact ⟨y,e⟩
  · rintro ⟨y,e⟩
    exact ⟨p y,e⟩

/-- Pull a computed scalar back to the new input (sec:packing). -/
lemma Seen.pull (h : Seen a f) (p : Y → X) : Seen (a.pull p) (fun y => f (p y)) := by
  obtain ⟨r,g,k⟩ := h
  exact ⟨r,g,fun y => k (p y)⟩

/-- Pull vector observations back to the new input (sec:packing). -/
lemma View.pull {A : Type} [AddCommGroup A] [Module F A] {u : X → A} (h : View a u)
    (p : Y → X) : View (a.pull p) (fun y => u (p y)) :=
  fun l => (h l).pull p

/-- A legal storage scheme for an independent input of type X (sec:packing). -/
structure Input (F X : Type) [Field F] (n : ℕ) where
  bank : Bank F X
  legal : Legal bank
  count : bank.count ≤ n
  single : bank.Single

namespace Input
variable {m n : ℕ} (l : Input F X n)

/-- Require a bank to contain the input layout of a specified value (sec:packing). -/
def Has (b : Bank F Y) (p : Y → X) := l.bank.pull p ≤ b

/-- Every layout is available from its own input bank (sec:packing). -/
lemma has : l.Has l.bank id := le_rfl

/-- Put a set of independent field values in single cells. -/
def singles [Fintype I] (u : X → I → F) : Bank F X :=
  ⟨I,fun x i _ => u x i⟩

lemma singles_legal [Fintype I] (u : X → I → F) (surj : Function.Surjective u) :
    Legal (singles u) := by
  let t : Rules F I I := {
    err := fun i j z => z i j - z i 0
    safe := fun i j => (Formula.read i j).sub (Formula.read i 0) }
  refine ⟨t,fun z => ?_⟩
  constructor
  · intro k
    obtain ⟨x,e⟩ := surj (fun i => z i 0)
    refine ⟨x,funext fun i => funext fun j => ?_⟩
    exact (sub_eq_zero.mp (k i j)).trans (congrFun e i).symm
  · rintro ⟨x,rfl⟩ i j
    exact sub_self _

def free (I : Type) [Fintype I] : Input F (I → F) (Fintype.card I) where
  bank := singles id
  legal := singles_legal _ Function.surjective_id
  count := le_rfl
  single _ _ _ := rfl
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
variable {m n : ℕ} {A B : Type} [Fintype F] [Fintype A] [AddCommGroup A] [Module F A]
    {a : Bank F X} {u : X → A}

/-- Choose linear coordinates using an exact field width (sec:packed). -/
def coords (h : Width F A n) : A ≃ₗ[F] (Fin n → F) := by
  have w : Module.finrank F A = n := by
    have k := Fintype.card_congr (Module.finBasis F A).equivFun.toEquiv
    rw [Fintype.card_fun,Fintype.card_fin] at k
    exact Nat.pow_right_injective (Fintype.one_lt_card_iff_nontrivial.mpr inferInstance)
      (k.symm.trans h)
  exact (Module.finBasisOfFinrankEq F A w).equivFun

namespace Input

/-- Lay out the input in the chosen field coordinates (sec:packed). -/
def fields (h : Width F A n) : Input F A n where
  bank := singles (coords h)
  legal := singles_legal _ (coords h).surjective
  single _ _ _ := rfl
  count := (Fintype.card_fin n).le

/-- Recover vector observations from the coordinate layout (sec:packed). -/
lemma view (h : Width F A n) (k : (fields h).Has a u) : View a u := by
  have z : View a (fun x => coords h (u x)) :=
    (View.bank ((fields h).bank.pull u)).mono k
  exact (z.linear (coords h).symm.toLinearMap).congr fun _ => (coords h).symm_apply_apply _

omit [Fintype F] in
/-- Access a physical field coordinate as a stored value (sec:packed). -/
lemma stored [Fintype I] {v : X → I → F} (k : (free I).Has a v) (i : I) :
    Stored a (fun x => v x i) :=
  Stored.mono (a:=((free I).bank.pull v)) ⟨i,fun _ => rfl⟩ k
end Input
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

namespace Input
variable {m n : ℕ} {A B : Type} (l : Input F A m) (r : Input F B n)
    {a b : Bank F X} {u : X → A} {v : X → B}

/-- Combine independent input layouts with additive cell budgets (sec:packing). -/
def prod : Input F (A × B) (m+n) where
  bank := (l.bank.pull Prod.fst).join (r.bank.pull Prod.snd)
  count := (Bank.count_join ..).trans_le (Nat.add_le_add l.count r.count)
  single := Bank.unite (fun x => l.single x.1) (fun x => r.single x.2)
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

/-- Preserve access to an input layout after enlargement (sec:packing). -/
lemma Has.mono (h : l.Has a u) (k : a ≤ b) : l.Has b u := le_trans h k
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
variable [Fintype I] {p : I → ℕ} (d : ∀ i, Input F A (p i))

/-- Combine independent input layouts of possibly different widths (sec:packing). -/
def array : Input F (I → A) (∑ i, p i) where
  bank := family fun i => (d i).bank.pull (fun x => x i)
  count := (count_family _).trans_le (sum_le_sum fun i _ => (d i).count)
  single x i := (d i.1).single (x i.1) i.2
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

/-- Repeat a fixed input layout over a finite index type (sec:packing). -/
def vec (I : Type) [Fintype I] (l : Input F A m) : Input F (I → A) (Fintype.card I * m) :=
  { array (p:=fun _ : I => m) (fun _ => l) with
    count := by simpa only [sum_const,card_univ,smul_eq_mul] using
      (array (p:=fun _ : I => m) (fun _ => l)).count }

/-- Read an individual entry from a repeated input layout (sec:packing). -/
lemma vec_at {w : X → I → A} (h : (vec I l).Has a w) (i : I) :
    l.Has a (fun x => w x i) := array_at (fun _ : I => l) h i

end Input
end MIPStar.GapFormal.HalfGap.Chip
end
