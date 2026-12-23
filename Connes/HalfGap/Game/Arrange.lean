import Connes.HalfGap.Base
import Connes.HalfGap.Game.ChipPattern
import Connes.HalfGap.Game.ChipProducts
import Connes.HalfGap.Game.ChipRow
import Connes.HalfGap.Game.Condition
import Connes.HalfGap.Game.Corner
import Connes.HalfGap.Game.CurveMinors
import Connes.HalfGap.Game.Local
import Connes.HalfGap.Game.MenuCost

/-! Expand a four-cell group to two pairs and a pair to two cells. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Codes
open Wire Curve Finset Module
open ScalePrice.Wire (evalAt)
open ScalePrice.SumTest (Degree)
open ScalePrice.Codes (Highest)
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F : Type} [Field F]
open Chip

lemma prolong {A B C : Type} [Fintype B] [Fintype C] (u : A ↪ B) (v : A ↪ C)
    (h : Fintype.card B ≤ Fintype.card C) :
    ∃ f : B ↪ C, ∀ a, f (u a) = v a := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  let X := Equiv.ofInjective (u.trans e) (u.trans e).injective
  let Y := Equiv.ofInjective v v.injective
  let Z := X.symm.trans Y
  refine ⟨e.trans Z.extendSubtype.toEmbedding,fun a => ?_⟩
  change Z.extendSubtype ((u.trans e) a) = _
  rw [Z.extendSubtype_apply_of_mem _ (Set.mem_range_self a)]
  change (Z (X a)).val = _
  simp only [Z,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl
variable {I : Type} (g : I → Shape)

abbrev Group (u : Shape → ℕ) := Σ i, Fin (u (g i))

def splitPos {u v : Shape → ℕ} (h : ∀ s, 2*u s ≤ v s) :
    Group g u × Fin 2 ↪ Group g v where
  toFun x := ⟨x.1.1,⟨2*x.1.2.val+x.2.val,by
    have := h (g x.1.1)
    omega⟩⟩
  inj' := by
    rintro ⟨⟨i,j⟩,k⟩ ⟨⟨a,b⟩,c⟩ e
    have z : i = a := congrArg Sigma.fst e
    subst a
    have m : 2*j.val+k.val = 2*b.val+c.val :=
      congrArg (fun x : Group g v => x.2.val) e
    have : j = b := Fin.ext (by omega)
    have : k = c := Fin.ext (by omega)
    simp_all

abbrev halves := splitPos g (u:=squares) (v:=doubles) (by rintro (_|_|_) <;> decide)

abbrev singles := splitPos g (u:=doubles) (v:=weight) (by rintro (_|_|_) <;> decide)

lemma group_size [Fintype I] (u : Shape → ℕ) :
    Fintype.card (Group g u) = ∑ i, u (g i) := by
  simp [Group,Fintype.card_sigma]

namespace Sites
variable [Fintype F] {E : Fin 14 ↪ F} {s : Fin 17 ↪ F} (D : Sites E s)

def split4 : D.row 3 × Fin 2 ↪ D.Pair where
  toFun x := if x.2 = 0 then Sum.inl ⟨x.1.val,D.sub31 x.1.property⟩ else Sum.inr x.1
  inj' := by
    rintro ⟨a,i⟩ ⟨b,j⟩ h
    fin_cases i <;> fin_cases j <;> simp_all [Subtype.ext_iff]

def cut2 : D.Pair → Fin 2 → D.Cell
  | .inl i, b =>
      if b = 0 then ⟨0,⟨i.val,D.sub10 i.property⟩⟩ else ⟨1,i⟩
  | .inr i, b =>
      if b = 0 then ⟨2,⟨i.val,D.sub32 i.property⟩⟩ else ⟨3,i⟩

def site : D.Pair → Node
  | .inl i => i.val
  | .inr i => i.val

lemma base_pair (i : D.row 3) (b : Fin 2) : D.site (D.split4 (i,b)) = i.val := by
  fin_cases b <;> rfl

lemma base_single (i : D.Pair) (b : Fin 2) : (D.cut2 i b).2.val = D.site i := by
  cases i <;> fin_cases b <;> rfl

def split2 : D.Pair × Fin 2 ↪ D.Cell where
  toFun := Function.uncurry D.cut2
  inj' := by
    rintro ⟨a,i⟩ ⟨b,j⟩ h
    cases a <;> cases b <;> fin_cases i <;> fin_cases j <;>
      simp_all [cut2,Function.uncurry,Sigma.mk.injEq,Subtype.ext_iff]
end Sites
end MIPStar.GapFormal.HalfGap.Codes
end

/-! Assign disjoint storage to the bank, keeping every required product at one node. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Codes
open Wire Curve Finset Module
open ScalePrice.Wire (evalAt)
open ScalePrice.SumTest (Degree)
open ScalePrice.Codes (Highest)
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F : Type} [Field F]
open Chip
variable {I : Type} (g : I → Shape)

lemma whole {u v : Shape → ℕ} (h : ∀ s, 2*u s ≤ v s) (i : I)
    (e : v (g i) ≤ 2*u (g i)) (j : Fin (v (g i))) :
    ∃ k : Fin (u (g i)), ∃ b, splitPos g h (⟨i,k⟩,b) = ⟨i,j⟩ := by
  refine ⟨⟨j.val/2,by omega⟩,⟨j.val%2,by omega⟩,?_⟩
  change (Sigma.mk i (⟨2*(j.val/2)+j.val%2,_⟩ : Fin (v (g i))) : Group g v) = _
  exact congrArg (Sigma.mk i) (Fin.ext (by simp; omega))

lemma gather {u v : Shape → ℕ} (h : ∀ s, 2*u s ≤ v s) (i : I)
    (e : v (g i) ≤ 2*u (g i)) {A : Group g v → Node} {B : Group g u → Node}
    (same : ∀ a b, A (splitPos g h (a,b)) = B a)
    (k : ∀ j l, B ⟨i,j⟩ = B ⟨i,l⟩) : ∀ j l, A ⟨i,j⟩ = A ⟨i,l⟩ := by
  intro j l
  obtain ⟨j',b,m⟩ := whole g h i e j
  obtain ⟨l',c,n⟩ := whole g h i e l
  rw [← m,← n,same,same,k]

lemma trivial_row {v : Shape → ℕ} (i : I) (e : v (g i) ≤ 1) (A : Group g v → Node) :
    ∀ j l, A ⟨i,j⟩ = A ⟨i,l⟩ := by
  intro j l
  have : j = l := by omega
  rw [this]

namespace Sites
variable [Fintype F] {E : Fin 14 ↪ F} {s : Fin 17 ↪ F} (D : Sites E s)
variable [Fintype I]

theorem distribute (n : (∑ i, weight (g i)) ≤ 16966324826223844)
    (p : (∑ i, doubles (g i)) ≤ 6826594914434973)
    (q : (∑ i, squares (g i)) ≤ 3310229162762600) :
    ∃ f : Group g weight ↪ D.Cell, ∀ i j k, (f ⟨i,j⟩).2.val = (f ⟨i,k⟩).2.val := by
  obtain ⟨a,b,c⟩ := D.counts
  obtain ⟨u⟩ : Nonempty (Group g squares ↪ D.row 3) :=
    Function.Embedding.nonempty_of_card_le (by rw [group_size,c]; exact q)
  let w := Function.Embedding.refl (Fin 2)
  obtain ⟨v,hv⟩ := prolong (halves g) ((u.prodMap w).trans D.split4)
    (by rw [group_size,b]; exact p)
  obtain ⟨f,hf⟩ := prolong (singles g) ((v.prodMap w).trans D.split2)
    (by rw [group_size,a]; exact n)
  let A := fun j => (f j).2.val
  let B := fun j => D.site (v j)
  let C := fun j => (u j).val
  have ab : ∀ j t, A (singles g (j,t)) = B j := by
    intro j t
    unfold A
    rw [hf]
    exact D.base_single (v j) t
  have bc : ∀ j t, B (halves g (j,t)) = C j := by
    intro j t
    unfold B
    rw [hv]
    exact D.base_pair (u j) t
  refine ⟨f,fun i => ?_⟩
  have two : ∀ j l, B ⟨i,j⟩ = B ⟨i,l⟩ := by
    by_cases h : g i = .four
    · exact gather g _ i (by rw [h]; decide) bc (trivial_row g i (by rw [h]; decide) C)
    · apply trivial_row g i _ B
      cases e : g i <;> simp_all only [doubles,Nat.le_refl,Nat.zero_le,not_true_eq_false]
  by_cases h : g i = .one
  · exact trivial_row g i (by rw [h]; decide) A
  · refine gather g _ i ?_ ab two
    cases e : g i with
    | one => contradiction
    | two | four => decide
end Sites
end MIPStar.GapFormal.HalfGap.Codes
end

/-! Pack each bank without losing any of its four-component reads. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Codes
open Wire Curve Finset Module
open ScalePrice.Wire (evalAt)
open ScalePrice.SumTest (Degree)
open ScalePrice.Codes (Highest)
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F : Type} [Field F]
open Chip

def into (h : Shape) (j : Fin 4) : Fin (weight h) :=
  if e : j.val < weight h then ⟨j.val,e⟩ else ⟨0,by cases h <;> decide⟩

omit [Field F] in
lemma stored (h : Shape) (z : Chunk F) (e : Proper h z) (j : Fin 4) :
    z ⟨(into h j).val,by
      have := (into h j).isLt
      have : weight h ≤ 4 := by cases h <;> decide
      omega⟩ = z j := by
  cases h with
  | one =>
    change ∀ j, z j = z 0 at e
    exact (e _).trans (e j).symm
  | two =>
    change ∀ j, j ≠ 1 → z j = z 0 at e
    fin_cases j
    · rfl
    · rfl
    · exact (e 2 (by decide)).symm
    · exact (e 3 (by decide)).symm
  | four => fin_cases j <;> rfl
variable {I X : Type} [Fintype F] {E : Fin 14 ↪ F} {s : Fin 17 ↪ F}

namespace Sites
variable (D : Sites E s)

/-- One point per block. Repeated selectors read padding by repeating component zero. -/
structure Address (I : Type) where
  cell : I → Fin 4 → D.Cell
  common : ∀ i j k, (cell i j).2.val = (cell i k).2.val

abbrev Record := D.Cell → F
variable {D}

def Address.load (p : D.Address I) (u : D.Record) : I → Chunk F :=
  fun i j => u (p.cell i j)
variable (D)

theorem put (a : Bank F X)
    (h : Room a 16966324826223844 6826594914434973 3310229162762600) :
    ∃ (p : D.Address a.I) (pack : X → D.Record), ∀ x, p.load (pack x) = a.val x := by
  obtain ⟨g,proper,n,k,m⟩ := h
  obtain ⟨f,hf⟩ := D.distribute g n k m
  let p : D.Address a.I :=
    ⟨fun i j => f ⟨i,into (g i) j⟩,fun i _ _ => hf i _ _⟩
  let val (x : X) (i : Group g weight) : F := a.val x i.1 ⟨i.2.val,by
    have := i.2.isLt
    have : weight (g i.1) ≤ 4 := by cases g i.1 <;> decide
    omega⟩
  refine ⟨p,fun x => Function.extend f (val x) (fun _ => 0),fun x => ?_⟩
  funext i j
  change Function.extend f (val x) (fun _ => 0) (f ⟨i,into (g i) j⟩) = _
  rw [f.injective.extend_apply]
  exact stored _ _ (proper x i) j

end Sites
end MIPStar.GapFormal.HalfGap.Codes
end

/-! Two records agree exactly as required
after including both sets of legality checks. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Codes
open Wire Curve Finset Module
open ScalePrice.Wire (evalAt)
open ScalePrice.SumTest (Degree)
open ScalePrice.Codes (Highest)
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F : Type} [Field F]
open Chip
variable [Fintype F] {E : Fin 14 ↪ F} {s : Fin 17 ↪ F}
variable {X Y T : Type} {D : Sites E s}

structure Instrument (D : Sites E s) (X : Type) where
  a : Bank F X
  p : D.Address a.I
  rule : Rules F a.I a.I
  pack : X → D.Record
  read : D.Record → X
  honest : ∀ x, p.load (pack x) = a.val x
  holds : ∀ x, rule.Holds (a.val x)
  sound : ∀ u, rule.Holds (p.load u) → p.load u = a.val (read u)

def equip (D : Sites E s) [Nonempty X]
    (l : Parcel F X 16966324826223844 6826594914434973 3310229162762600) :
    {j : Instrument D X // j.a = l.bank} := by
  let p := Classical.choose (D.put l.bank l.room)
  let k := Classical.choose_spec (D.put l.bank l.room)
  let r := Classical.choose l.legal
  have m : ∀ z, r.Holds z ↔ ∃ x, z = l.bank.val x := Classical.choose_spec l.legal
  have b (u : D.Record) : ∃ x, r.Holds (p.load u) → p.load u = l.bank.val x := by
    by_cases h : r.Holds (p.load u)
    · obtain ⟨x,e⟩ := (m _).mp h
      exact ⟨x,fun _ => e⟩
    · exact ⟨Classical.arbitrary _,fun g => (h g).elim⟩
  exact ⟨⟨l.bank,p,r,Classical.choose k,fun u => Classical.choose (b u),
    Classical.choose_spec k,fun x => (m _).mpr ⟨x,rfl⟩,fun u => Classical.choose_spec (b u)⟩,rfl⟩

structure Matchup (l : Instrument D X) (m : Instrument D Y) (P Q : X → Y → Prop) where
  U : Type
  [fin : Fintype U]
  A : U → (l.a.I → Chunk F) → F
  B : U → (m.a.I → Chunk F) → F
  ca : ∀ i, Formula (A i)
  cb : ∀ i, Formula (B i)
  yes : ∀ x y, P x y → ∀ i, A i (l.a.val x) = B i (m.a.val y)
  check : ∀ u v, (∀ i, A i (l.p.load u) = B i (m.p.load v)) → Q (l.read u) (m.read v)
attribute [instance] Matchup.fin

namespace Matchup
variable {l : Instrument D X} {m : Instrument D Y} {P Q : X → Y → Prop}

def blank (h : ∀ x y, Q x y) : Matchup l m P Q where
  U := Unit
  A _ _ := 0
  B _ _ := 0
  ca _ := .const _
  cb _ := .const _
  yes _ _ _ _ := rfl
  check _ _ _ := h _ _

omit [Fintype F] in
lemma view {a : Bank F X} {p : X → T → F} (h : View a p) :
    ∃ f : T → (a.I → Chunk F) → F, (∀ i, Formula (f i)) ∧
      ∀ i x, f i (a.val x) = p x i := by
  have b (i : T) := h (LinearMap.proj i)
  unfold Seen at b
  choose f w e using b
  exact ⟨f,w,e⟩

theorem make [Fintype T] {p : X → T → F} {q : Y → T → F}
    (u : View l.a p) (v : View m.a q) (good : ∀ x y, P x y → p x = q y)
    (back : ∀ x y, p x = q y → Q x y) : Nonempty (Matchup l m P Q) := by
  obtain ⟨f,hf,ef⟩ := view u
  obtain ⟨g,hg,eg⟩ := view v
  let A : T ⊕ (l.a.I × Fin 4) ⊕ (m.a.I × Fin 4) → (l.a.I → Chunk F) → F :=
    Sum.elim f (Sum.elim (Function.uncurry l.rule.err) (fun _ _ => 0))
  let B : T ⊕ (l.a.I × Fin 4) ⊕ (m.a.I × Fin 4) → (m.a.I → Chunk F) → F :=
    Sum.elim g (Sum.elim (fun _ _ => 0) (Function.uncurry m.rule.err))
  refine ⟨⟨_,A,B,?_,?_,?_,?_⟩⟩
  · rintro (i|⟨i,j⟩|⟨i,j⟩)
    · exact hf i
    · exact l.rule.safe i j
    · exact .const 0
  · rintro (i|⟨i,j⟩|⟨i,j⟩)
    · exact hg i
    · exact .const 0
    · exact m.rule.safe i j
  · rintro x y h (i|⟨i,j⟩|⟨i,j⟩)
    · exact (ef i x).trans ((congrFun (good x y h) i).trans (eg i y).symm)
    · exact l.holds x i j
    · exact (m.holds y i j).symm
  intro x y h
  have a := l.sound x (fun i j => h (.inr (.inl (i,j))))
  have b := m.sound y (fun i j => (h (.inr (.inr (i,j)))).symm)
  apply back
  funext i
  rw [← ef,← eg,← a,← b]
  exact h (.inl i)
end Matchup
end MIPStar.GapFormal.HalfGap.Codes
end

/-! A single recovered label alphabet and a total record map, also on failure. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Codes
open Wire Curve Finset Module
open ScalePrice.Wire (evalAt)
open ScalePrice.SumTest (Degree)
open ScalePrice.Codes (Highest)
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F : Type} [Field F]
variable [Fintype F] (s : Fin 17 ↪ F)

def Honest (l : Outcome F) := ok l = true ∧ Thin s (decoded l).val

def get {E : Fin 14 ↪ F} (D : Sites E s) (l : Outcome F) := D.entry (decoded l).val

theorem realizes {E : Fin 14 ↪ F} (D : Sites E s) (h : s 0 = 0) (v : D.Record) :
    ∃ l, Honest s l ∧ get s D l = v := by
  obtain ⟨f,k,e⟩ := D.complete h v
  exact ⟨some ⟨f,k.1⟩,⟨rfl,k⟩,e⟩

end MIPStar.GapFormal.HalfGap.Codes
end

/-! Sixteen summation coordinates on a fourteen-point grid. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.SumTest
open Wire Finset
open ScalePrice.SumTest (Degree)
open ScalePrice.Wire (evalAt)
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F : Type} [Field F]
open Polynomial
open scoped Polynomial

def Individual (n : ℕ) (f : Path F → F) : Prop :=
  ∀ j : Fin 16, ∀ z : Path F, Degree n (fun t => f (Function.update z j t))

/-- Sixteen indices into the fourteen chosen field elements (sec:sums). -/
abbrev Grid := Fin 16 → Fin 14

/-- Coordinates of the summation grid not yet fixed at a given stage (sec:sums). -/
abbrev Rest (j : Fin 17) := {i : Fin 16 // j.val ≤ i.val} → Fin 14

/-- Identify the initial suffix with the entire grid (sec:sums). -/
def firstGrid : Grid ≃ Rest 0 where
  toFun v i := v i
  invFun w i := w ⟨i,Nat.zero_le _⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Prepend a chosen index to the remaining suffix (sec:sums). -/
def combine (j : Fin 16) (a : Fin 14) (v : Rest j.succ) : Rest j.castSucc :=
  fun i => if h : j.val+1 ≤ i.val.val then v ⟨i.val,h⟩ else a

/-- Separate the next grid coordinate bijectively from the later ones (sec:sums). -/
def peel (j : Fin 16) : (Fin 14 × Rest j.succ) ≃ Rest j.castSucc where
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
variable (E : Fin 14 ↪ F)

/-- Realize a grid index as a field point (sec:sums). -/
def grid (u : Grid) : Path F := fun i => E (u i)

/-- Use challenges before the stage and grid entries at all remaining coordinates (sec:sums). -/
def fill (j : Fin 17) (z : Path F) (w : Rest j) : Path F :=
  fun i => if h : j.val ≤ i.val then E (w ⟨i,h⟩) else z i

/-- Partial sum after the specified number of challenges (sec:sums). -/
def claims (f : Path F → F) (z : Path F) (j : Fin 17) := ∑ v : Rest j, f (fill E j z v)

/-- The initial claim sums over the entire grid (sec:sums). -/
lemma initial (f : Path F → F) (z : Path F) : claims E f z 0 = ∑ u, f (grid E u) := by
  rw [claims,← firstGrid.sum_comp]
  refine sum_congr rfl fun i _ => congrArg f ?_
  funext j
  simp [fill,firstGrid,grid]

/-- The last claim evaluates the function on the challenge point (sec:sums). -/
lemma terminal (f : Path F → F) (z : Path F) :
    claims E f z (Fin.last 16) = f z := by
  letI : IsEmpty {i : Fin 16 // (Fin.last 16).val ≤ i.val} :=
    ⟨fun i => (Nat.not_le.mpr i.val.isLt) i.property⟩
  rw [claims,Fintype.sum_unique]
  apply congrArg f
  funext i
  exact dif_neg (Nat.not_le.mpr i.isLt)
variable (E : Fin 14 ↪ F) (j : Fin 16) (z : Path F) (v : Rest j.succ)

/-- Extend the known prefix by zero outside its visible part (sec:sums). -/
def previous (j : Fin 16) (u : Past F j) : Path F :=
  fun i => if h : i.val < j.val then u ⟨i.val,h⟩ else 0

/-- Insert a current field value between the visible past and a fixed grid suffix (sec:sums). -/
def replace (u : Past F j) (v : Rest j.succ) (t : F) :=
  Function.update (fill E j.succ (previous j u) v) j t

/-- Using the current challenge gives the next filled point (sec:sums). -/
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

/-- Using the next grid index gives the previous filled point (sec:sums). -/
lemma prev_fill (a : Fin 14) :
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
variable (f : Path F → F)

/-- Univariate stage sum at a fixed visible prefix (sec:sums). -/
def partialAt (u : Past F j) (t : F) := ∑ v : Rest j.succ, f (replace E j u v t)

/-- Evaluate the stage polynomial at the challenge to recover the next claim (sec:sums). -/
lemma current : claims E f z j.succ = partialAt E j f (past j z) (z j) := by
  simp only [claims,partialAt,next_fill]

/-- Sum the stage polynomial over the chosen nodes to recover the preceding claim (sec:sums). -/
lemma prior : claims E f z j.castSucc = ∑ i, partialAt E j f (past j z) (E i) := by
  rw [claims,← (peel j).sum_comp,Fintype.sum_prod_type]
  simp only [peel,Equiv.coe_fn_mk,prev_fill,partialAt]

/-- An individual degree bound of 39 suffices for the short stage report (sec:sums). -/
theorem reportable (u : Past F j) (h : Individual 39 f) :
    ∃ a : Wire.Report F, ∀ t, evalAt (n:=39) t a = partialAt E j f u t := by
  exact Degree.letters (Degree.sum
    (v:=fun v t => f (replace E j u v t)) (fun v => h j (fill E j.succ (previous j u) v)))

/-- Product of univariate Lagrange basis polynomials for one grid node (sec:directions). -/
def cardinal (a : Grid) (z : Path F) :=
  ∏ i, (Lagrange.basis univ E (a i)).eval (z i)

/-- The product basis is a Kronecker delta on the grid (sec:directions). -/
lemma at_node (a b : Grid) :
    cardinal E a (grid E b) = if a = b then 1 else 0 := by
  unfold cardinal grid
  split
  next h =>
    subst b
    exact prod_eq_one fun i _ => Lagrange.eval_basis_self E.injective.injOn (mem_univ _)
  next h =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (Lagrange.eval_basis_of_ne hi (mem_univ _))

/-- Every cardinal function has individual degree at most thirteen (sec:directions). -/
lemma cardinal_degree (a : Grid) : Individual 13 (cardinal E a) := by
  intro j z
  let k := ∏ i ∈ univ.erase j, (Lagrange.basis univ E (a i)).eval (z i)
  refine ⟨Lagrange.basis univ E (a j)*C k,?_,?_⟩
  · refine natDegree_mul_le.trans ?_
    rw [natDegree_C,Lagrange.natDegree_basis E.injective.injOn (mem_univ _),
      card_univ,Fintype.card_fin]
  · intro t
    dsimp only
    rw [eval_mul,eval_C,cardinal,← mul_prod_erase _ _ (mem_univ j),Function.update_self]
    exact congrArg _ (prod_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1])
end MIPStar.GapFormal.HalfGap.SumTest
end

/-! Interpolate a weight at one grid
node and multiply by at most two selector coefficients. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.SumTest
open Wire Finset
open ScalePrice.SumTest (Degree)
open ScalePrice.Wire (evalAt)
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F : Type} [Field F]
open Codes
variable [Fintype F] (E : Fin 14 ↪ F) (s : Fin 17 ↪ F)
    {f : Point F → F}

omit [Field F] [Fintype F] in
lemma update_cons (z : Path F) (i : Fin 16) (u t : F) :
    (Fin.cons u (Function.update z i t) : Point F) =
      Function.update (Fin.cons u z) i.succ t := by
  funext k
  induction k using Fin.cases with
  | zero => simp [Function.update_of_ne (Ne.symm (Fin.succ_ne_zero i))]
  | succ k =>
    by_cases h : k = i
    · subst k; simp
    · have q : k.succ ≠ i.succ := fun e => h (Fin.succ_injective 16 e)
      rw [Fin.cons_succ,Function.update_of_ne h,Function.update_of_ne q,Fin.cons_succ]

lemma coefficient (h : Codes.Legal f) (r : Level) :
    Individual 13 (fun z => selectAt E s f z r) := by
  intro j z
  have b (a : Fin 14) := coordinates s h j.succ (Fin.cons (E a) z)
  simp only [selectAt,readout,spot,update_cons]
  exact Degree.sum (v:=fun a t =>
    f (chart s (Function.update (Fin.cons (E a) z) j.succ t))*dual E ⟨r.val,by omega⟩ a)
    (fun a => (b a).mul (Degree.const 0 _))

abbrev Integrand (F : Type) := Path F → (Level → F) → F

def applyAt (f : Point F → F) (g : Integrand F) (z : Path F) :=
  g z (selectAt E s f z)
variable {E s} (D : Sites E s)

def Represents (u : D.Record → F) (g : Integrand F) :=
  ∀ f, Codes.Legal f → Individual 39 (applyAt E s f g) ∧
    ∑ i, applyAt E s f g (grid E i) = u (D.entry f)

lemma localTerm (i : Grid) (w : (Level → F) → F)
    (h : ∀ f, Codes.Legal f → Individual 26 (fun z => w (selectAt E s f z))) :
    ∀ f, Codes.Legal f →
      Individual 39 (applyAt E s f (fun z v => cardinal E i z*w v)) ∧
      ∑ j, applyAt E s f (fun z v => cardinal E i z*w v) (grid E j) =
        w (selectAt E s f (grid E i)) := by
  intro f k
  refine ⟨fun j z => (cardinal_degree E i j z).mul (h f k j z),?_⟩
  simp [applyAt,at_node]
variable {I : Type} (p : D.Address I)

lemma constant (c : F) :
    ∃ g, Represents D (fun _ => c) g :=
  ⟨_,fun _ k => localTerm (E:=E) (s:=s) 0 (fun _ => c)
    (fun _ _ _ _ => Degree.const 26 c) _ k⟩

lemma projection (i : I) (j : Fin 4) :
    ∃ g, Represents D (fun v => p.load v i j) g :=
  ⟨_,fun _ k => localTerm (E:=E) (s:=s) (p.cell i j).2.val
    (fun w => w (p.cell i j).1)
    (fun _ h a z => (coefficient E s h _ a z).mono (by decide)) _ k⟩

lemma product (i : I) (j k : Fin 4) :
    ∃ g, Represents D (fun v => p.load v i j*p.load v i k) g := by
  have r := localTerm (E:=E) (s:=s) (p.cell i j).2.val
    (fun w => w (p.cell i j).1*w (p.cell i k).1)
    (fun _ h a z => (coefficient E s h _ a z).mul (coefficient E s h _ a z))
  refine ⟨_,fun f b => ⟨(r f b).1, (r f b).2.trans ?_⟩⟩
  change _ = selectAt E s f (grid E (p.cell i j).2.val) (p.cell i j).1 *
    selectAt E s f (grid E (p.cell i k).2.val) (p.cell i k).1
  rw [p.common i k j]

end MIPStar.GapFormal.HalfGap.SumTest
end
