import Connes.GapFormal.PanelMass
import Connes.GapFormal.SlotPower

/-! sec:packed. A square prompt or an additional prompt on either side. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Tableau
open Signal (Draw)
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open BridgeWalsh (ip ip_self ip_sum_r ip_smul_r ip_adj ip_adj' sq_scale sq_sub sq_unit)
open BridgeHybrid (group part part_mul)
open Matrix Finset Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
local notation "N₂" => BridgeJoin.sq
local notation "U" => Draw.uniform
open BridgeJoin (sq_nonnegative)
local notation "coarse" => BridgeHybrid.part
open BridgeHybrid (mismatch)
open Travel
open Channel (Actor)
open Channel.Actor (pvm Opposite left right)
open BridgeJoin (event event_nn)
open Passage
open Incidence (Pairing Design Label)
open Panel (Face word)

section

/-- Square, joint, mirror and reference roles with labels on the third role. -/
inductive Role (L : Type) where
  | one
  | two
  | three (l : L)
  | ask
  | mirror
  | ref (i : Fin 3)
  deriving Fintype, DecidableEq

/-- The first square role witnesses nonemptiness. -/
instance {L : Type} : Nonempty (Role L) := ⟨.one⟩

variable {L : Type} [Fintype L]

/-- Enumerate the roles by four singletons, third labels and reference indices. -/
def names : Role L ≃ Option (Option (Option (Option (L ⊕ Fin 3)))) where
  toFun
    | .one => none
    | .two => some none
    | .ask => some (some none)
    | .mirror => some (some (some none))
    | .three l => some (some (some (some (.inl l))))
    | .ref i => some (some (some (some (.inr i))))
  invFun
    | none => .one
    | some none => .two
    | some (some none) => .ask
    | some (some (some none)) => .mirror
    | some (some (some (some (.inl l)))) => .three l
    | some (some (some (some (.inr i)))) => .ref i
  left_inv := by rintro (_|_|_|_|_|_ ) <;> rfl
  right_inv := by rintro (_|(_|(_|(_|(_|_))))) <;> rfl

/-- Expand a sum over the role type by constructors. -/
lemma sum_role {E : Type} [AddCommMonoid E] (f : Role L → E) :
    (∑ x, f x) = f .one + f .two + (∑ i, f (.three i)) + f .ask + f .mirror +
      (∑ i, f (.ref i)) := by
  rw [← Equiv.sum_comp names.symm f]
  simp only [Fintype.sum_option,Fintype.sum_sum_type,names,Equiv.coe_fn_symm_mk]
  simp only [add_assoc]
  rw [add_left_comm (f .mirror),add_left_comm (f .ask)]

/-- Alice's roles with all third-row labels. -/
abbrev AKey := Role Label
/-- Bob's roles with one third-column label. -/
abbrev BKey := Role Unit

/-- Number of visible aliases assigned to each Alice role. -/
def countA : AKey → ℕ
  | .one => 33*4
  | .two => 43*4
  | .three _ => 1
  | .ask => 54*4
  | .mirror => 22*4
  | .ref _ => 10*4

/-- Number of visible aliases assigned to each Bob role. -/
def countB : BKey → ℕ
  | .one => 32
  | .two => 49
  | .three _ => 48
  | .ask => 66
  | .mirror => 28
  | .ref _ => 11

/-- Alice's full question including its alias. -/
abbrev Alice := Σ x, Fin (countA x)
/-- Bob's full question including its alias. -/
abbrev Bob := Σ y, Fin (countB y)

/-- Alice has exactly 1024 questions. -/
lemma sizeA : Fintype.card Alice = 1024 := by
  rw [Fintype.card_sigma,sum_role]
  simp [countA,Incidence.Label]

/-- Bob has exactly 256 questions. -/
lemma sizeB : Fintype.card Bob = 256 := by
  rw [Fintype.card_sigma,sum_role]
  simp [countB]

end

/-! sec:packed. Each player can fix one private alias per prompt. -/
section

/-- Exhibit a valid Alice question. -/
instance : Nonempty Alice := ⟨⟨.one,⟨0,by decide⟩⟩⟩
/-- Exhibit a valid Bob question. -/
instance : Nonempty Bob := ⟨⟨.one,⟨0,by decide⟩⟩⟩

/-- Every Alice role has an alias. -/
lemma positiveA (x : AKey) : 0 < countA x := by cases x <;> simp [countA]
/-- Every Bob role has an alias. -/
lemma positiveB (x : BKey) : 0 < countB x := by cases x <;> simp [countB]

variable {X Y : Type} [Fintype X] [Fintype Y] (m : X → ℕ) (n : Y → ℕ)

/-- Choose one alias per role whose weighted cost is no larger than the original sum. -/
lemma select (hm : ∀ x, 0 < m x) (v : (Σ x, Fin (m x)) → ℝ) :
    ∃ i : ∀ x, Fin (m x), ∑ x, m x * v ⟨x,i x⟩ ≤ ∑ a, v a := by
  have h (x : X) : ∃ i : Fin (m x), ∀ j : Fin (m x), v ⟨x,i⟩ ≤ v ⟨x,j⟩ := by
    obtain ⟨i,_,he⟩ := exists_min_image univ (fun j : Fin (m x) => v ⟨x,j⟩)
      ⟨⟨0,hm x⟩,mem_univ _⟩
    exact ⟨i, fun j => he j (mem_univ j)⟩
  choose i hi using h
  refine ⟨i,?_⟩
  rw [Fintype.sum_sigma]
  refine sum_le_sum fun x _ => ?_
  have h' := sum_le_sum (s:=univ) fun j _ => hi x j
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using h'

/-- Fix aliases on both sides at no increase in weighted cost. -/
lemma select_pair (hm : ∀ x, 0 < m x) (hn : ∀ y, 0 < n y)
    (v : (Σ x, Fin (m x)) → (Σ y, Fin (n y)) → ℝ) :
    ∃ (i : ∀ x, Fin (m x)) (j : ∀ y, Fin (n y)),
      ∑ x, ∑ y, m x * (n y : ℝ) * v ⟨x,i x⟩ ⟨y,j y⟩ ≤ ∑ a, ∑ b, v a b := by
  obtain ⟨i,hi⟩ := select m hm (fun a => ∑ b, v a b)
  obtain ⟨j,hj⟩ := select n hn (fun b => ∑ x, m x * v ⟨x,i x⟩ b)
  refine ⟨i,j,le_trans ?_ hi⟩
  simp only [mul_sum] at hj ⊢
  rw [sum_comm,sum_comm (f:=fun b x => m x * v ⟨x,i x⟩ b)] at hj
  refine le_trans (le_of_eq ?_) hj
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

end

/-! sec:packed. Actual uniform free game. -/
section
variable {Q W V I O A B C : Type} [Fintype Q] [Fintype W] [Fintype I] [Fintype O]
    [AddCommGroup V] [Fintype V] [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq Q] [DecidableEq W] [DecidableEq V]
    [DecidableEq I] [DecidableEq O] [DecidableEq C]
    (T : Face Q V I C A B) (S : Face W V O C B A)
variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Module F V]
    (G : Design F V) (P : Pairing F V)

section

/-- Exact ordered prompt pairs, with the two merged data readouts at 11. -/
def bad : AKey → BKey → A → B → Bool
  | .one, .one => Panel.test11 T S
  | .one, .two => Tile.disagree T.spin T.seed
  | .one, .three _ => Tile.disagree (fun a => Tile.fuse (word T S a)) T.seed
  | .two, .one => Tile.disagree S.seed S.spin
  | .two, .three _ => Tile.disagree (fun a => Tile.fuse (word T S a)) S.spin
  | .three i, .one => Tile.disagree S.seed (Tile.col G P (word S T) i)
  | .three i, .two => Tile.disagree T.spin (Tile.col G P (word S T) i)
  | .three i, .three _ => Tile.disagree (fun a => Tile.fuse (word T S a))
      (Tile.last G P (word S T) i)
  | .ask, .one => Panel.testD T
  | .ask, .mirror => Panel.testM T
  | .ask, .ref i => Panel.testJ T i
  | .two, .ref i => Panel.testX T i
  | .one, .ask => fun a b => Panel.testD S b a
  | .mirror, .ask => fun a b => Panel.testM S b a
  | .ref i, .ask => fun a b => Panel.testJ S i b a
  | .ref i, .two => fun a b => Panel.testX S i b a
  | _, _ => fun _ _ => false

/-- All aliases receive unit question weight. -/
def game : Game Alice Bob A B where
  w _ _ := 1
  w_nonneg _ _ := by norm_num
  V x y a b := !bad T S G P x.1 y.1 a b

omit [Fintype Q] [Fintype W] [Fintype I] [Fintype O] [Fintype A] [Fintype B] [Fintype C] in
/-- The rejection predicate on the actual questions is the role comparison. -/
lemma reject_eq (x : Alice) (y : Bob) (a : A) (b : B) :
    Connes.Dinur.BridgeJoin.reject (game T S G P) x y a b = bad T S G P x.1 y.1 a b := by
  simp [BridgeJoin.reject,game]

omit [Fintype Q] [Fintype W] [Fintype I] [Fintype O] [Fintype A] [Fintype B] [Fintype C] in
/-- Compute total question weight from the two alphabet sizes. -/
lemma total : (game T S G P).total = 1024*256 := by
  simp only [Game.total,game,sum_const,card_univ,nsmul_eq_mul,sizeA,sizeB,mul_one]
  norm_num

omit [Fintype Q] [Fintype W] [Fintype I] [Fintype O] [Fintype A] [Fintype B] [Fintype C] in
/-- The physical question law is independent and uniform. -/
lemma free : Power.Free (game T S G P) := by
  intro x y
  rw [Game.μ,total]
  simp only [game,Draw.uniform,sizeA,sizeB]
  norm_num

end

/-! sec:packed. A uniform finite codomain for all prompt comparisons. -/

/-- Represent nonrejection by equality of two finite summaries. -/
def Equivalent (test : A → B → Bool) : Prop :=
  ∃ (l : A → A → Bool) (r : B → A → Bool), ∀ a b, test a b = false ↔ l a = r b

omit [Fintype A] [Fintype B] in
/-- Encode an ordinary comparison. -/
lemma code {E : Type} [DecidableEq E] (l : A → E) (r : B → E) :
    Equivalent (fun a b => decide (l a ≠ r b)) := by
  refine ⟨fun a t => decide (l t = l a),fun b t => decide (l t = r b),?_⟩
  intro a b
  simp only [decide_eq_false_iff_not,not_not]
  constructor
  · intro h
    rw [h]
  intro h
  have w := congrFun h a
  simpa using w.symm

omit [Fintype A] [Fintype B] in
/-- Encode a comparison with the arguments reversed. -/
lemma revCode {E : Type} [DecidableEq E] (r : B → E) (l : A → E) :
    Equivalent (fun a b => decide (r b ≠ l a)) := by
  simp_rw [@ne_comm E (r _) (l _)]
  exact code l r

omit [Fintype A] [Fintype B] in
/-- Encode an unused prompt pair by constant summaries. -/
lemma ignore : Equivalent (fun (_ : A) (_ : B) => false) :=
  ⟨fun _ _ => false,fun _ _ => false,fun _ _ => by simp⟩

omit [Fintype A] [Fintype B] in
/-- Encode vector disagreement as a comparison. -/
lemma tilecode {E : Type} (l : A → E) (r : B → E) :
    Equivalent (Tile.disagree l r) := by
  have e : Tile.disagree l r = (fun a b => mismatch (l a) (r b)) := by
    funext a b
    simp [Tile.disagree,mismatch]
  rw [e]
  exact code _ _

omit [Fintype Q] [Fintype W] [Fintype I] [Fintype O] [Fintype A] [Fintype B] [Fintype C] in
/-- Find a finite comparison code for every pair of roles. -/
lemma coded (x : AKey) (y : BKey) : Equivalent (bad T S G P x y) := by
  cases x <;> cases y
  · exact code (ticket S.toTags S.report) (ticket T.toTags T.report)
  · exact tilecode T.spin T.seed
  · rename_i t
    exact tilecode (fun a => Tile.fuse (word T S a)) T.seed
  · exact revCode (fun a => ((S.label a).1,S.old a)) (fun b => (S.ask (S.seed b),S.answer b))
  · exact ignore
  · exact ignore
  · exact tilecode S.seed S.spin
  · exact ignore
  · rename_i t
    exact tilecode (fun a => Tile.fuse (word T S a)) S.spin
  · exact ignore
  · exact ignore
  · rename_i t
    exact code (fun a => T.scheme.block t (T.spin a)) (fun b => T.scheme.block t (T.twin b).2)
  · rename_i i
    exact tilecode S.seed (Tile.col G P (word S T) i)
  · rename_i i
    exact tilecode T.spin (Tile.col G P (word S T) i)
  · rename_i i t
    exact tilecode (fun a => Tile.fuse (word T S a)) (Tile.last G P (word S T) i)
  · exact ignore
  · exact ignore
  · exact ignore
  · exact code (fun a => ((T.label a).1,T.old a)) (fun b => (T.ask (T.seed b),T.answer b))
  · exact ignore
  · exact ignore
  · exact ignore
  · exact code T.label T.twin
  · rename_i t
    exact code (fun a => T.scheme.test t (T.label a)) (fun b => T.scheme.ref t (T.twin b))
  · exact ignore
  · exact ignore
  · exact ignore
  · exact revCode S.label S.twin
  · exact ignore
  · exact ignore
  · exact ignore
  · rename_i i
    exact revCode (fun a => S.scheme.block i (S.spin a)) (fun b => S.scheme.block i (S.twin b).2)
  · exact ignore
  · rename_i i
    exact revCode (fun a => S.scheme.test i (S.label a)) (fun b => S.scheme.ref i (S.twin b))
  · exact ignore
  · exact ignore

omit [Fintype Q] [Fintype W] [Fintype I] [Fintype O] [Fintype B] [Fintype C] in
/-- The free game has a common finite comparison alphabet. -/
theorem comparison : Comparison (game T S G P) := by
  choose l r w using coded T S G P
  refine ⟨A → Bool,inferInstance,fun x y => l x.1 y.1,fun x y => r x.1 y.1,?_⟩
  intro x y a b
  simp only [game,Bool.not_eq_true',w]

end

/-! sec:packed. Regroup ordered prompt masses using integer weights. -/

/-- Sum the costs of one row using Bob's role multiplicities. -/
def columns (u : AKey → BKey → ℝ) (x : AKey) :=
  32*u x .one + 49*u x .two + 48*u x (.three ()) + 66*u x .ask + 28*u x .mirror +
  11*∑ i, u x (.ref i)

/-- Sum ordered prompt costs with both players' multiplicities. -/
def ordered (u : AKey → BKey → ℝ) :=
  ∑ x, ∑ y, (countA x:ℝ)*(countB y:ℝ)*u x y

/-- Collect the contribution of a fixed Alice role. -/
lemma pay_columns (u : AKey → BKey → ℝ) (x : AKey) :
    ∑ y, (countA x:ℝ)*(countB y:ℝ)*u x y = countA x * columns u x := by
  simp only [mul_assoc,← mul_sum]
  congr 1
  rw [sum_role]
  norm_num [Fintype.sum_unique,columns,countB,← mul_sum]

/-- Expand the outer role sum using Alice's multiplicities. -/
lemma pay_rows (u : AKey → BKey → ℝ) :
    ordered u = 4*(33*columns u .one + 43*columns u .two +
      74*(U Label).E (fun i => columns u (.three i)) + 54*columns u .ask +
      22*columns u .mirror + 10*∑ i, columns u (.ref i)) := by
  simp only [ordered,pay_columns]
  rw [sum_role]
  simp only [countA,Nat.cast_mul,Nat.cast_ofNat,Draw.E,Draw.uniform,Incidence.Label,
    Fintype.card_fin,← mul_sum,Nat.cast_one]
  ring

/-! sec:packed. Integer-weighted fee on the actual prompt tests. -/
variable {Q W V I O A B C : Type} [Fintype Q] [Fintype W] [Fintype I] [Fintype O]
    [AddCommGroup V] [Fintype V] [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq Q] [DecidableEq W] [DecidableEq V]
    [DecidableEq I] [DecidableEq O] [DecidableEq C]
    (T : Face Q V I C A B) (S : Face W V O C B A)
variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Module F V]
    (G : Design F V) (P : Pairing F V)
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (v : ι × κ → ℂ) (M : AKey → Projectors A ι) (N : BKey → Projectors B κ)

section

/-- Restrict the prompt measurements to the square rows and columns. -/
def board : Board Label A B ι κ where
  row1 := M .one
  row2 := M .two
  row3 i := M (.three i)
  col1 := N .one
  col2 := N .two
  col3 := N (.three ())

/-- Actual event cost at an ordered pair of roles. -/
def fee (x : AKey) (y : BKey) := event v (M x) (N y) (bad T S G P x y)

/-- Weighted panel loss for the extracted measurements. -/
def due := Panel.mass T S (board M N) v (M .ask) (N .ask) (N .mirror) (M .mirror)
  (fun i => N (.ref i)) (fun i => M (.ref i)) G P

/-- An unused prompt pair costs zero. -/
lemma unused (m : Projectors A ι) (n : Projectors B κ) :
    event v m n (fun _ _ => false) = 0 := by simp [event]

omit [Fintype Q] [Fintype W] [Fintype I] [Fintype O] [Fintype C] in
/-- Collect column contributions for the first row. -/
lemma column0 : columns (fee T S G P v M N) .one =
    32*event v (M .one) (N .one) (Panel.test11 T S) +
    49*event v (M .one) (N .two) (Tile.disagree T.spin T.seed) +
    48*event v (M .one) (N (.three ())) (Tile.disagree (fun a => Tile.fuse (word T S a)) T.seed) +
    66*event v (M .one) (N .ask) (fun a b => Panel.testD S b a) := by
  change 32*event v (M .one) (N .one) (Panel.test11 T S) +
    49*event v (M .one) (N .two) (Tile.disagree T.spin T.seed) +
    48*event v (M .one) (N (.three ())) (Tile.disagree (fun a => Tile.fuse (word T S a)) T.seed) +
    66*event v (M .one) (N .ask) (fun a b => Panel.testD S b a) +
    28*event v (M .one) (N .mirror) (fun _ _ => false) +
    11*(∑ j : Fin 3, event v (M .one) (N (.ref j)) (fun _ _ => false)) = _
  simp only [unused,sum_const_zero,mul_zero,add_zero]

omit [Fintype Q] [Fintype W] [Fintype I] [Fintype O] [Fintype C] in
/-- Collect column contributions for the second row. -/
lemma column1 : columns (fee T S G P v M N) .two =
    32*event v (M .two) (N .one) (Tile.disagree S.seed S.spin) +
    48*event v (M .two) (N (.three ())) (Tile.disagree (fun a => Tile.fuse (word T S a)) S.spin) +
    11*(∑ i, event v (M .two) (N (.ref i)) (Panel.testX T i)) := by
  change 32*event v (M .two) (N .one) (Tile.disagree S.seed S.spin) +
    49*event v (M .two) (N .two) (fun _ _ => false) +
    48*event v (M .two) (N (.three ())) (Tile.disagree (fun a => Tile.fuse (word T S a)) S.spin) +
    66*event v (M .two) (N .ask) (fun _ _ => false) +
    28*event v (M .two) (N .mirror) (fun _ _ => false) +
    11*(∑ i, event v (M .two) (N (.ref i)) (Panel.testX T i)) = _
  simp only [unused,mul_zero,add_zero]

omit [Fintype Q] [Fintype W] [Fintype I] [Fintype O] [Fintype C] in
/-- Collect column contributions for a labeled third row. -/
lemma column2 (i : Label) : columns (fee T S G P v M N) (.three i) =
    32*event v (M (.three i)) (N .one) (Tile.disagree S.seed (Tile.col G P (word S T) i)) +
    49*event v (M (.three i)) (N .two) (Tile.disagree T.spin (Tile.col G P (word S T) i)) +
    48*event v (M (.three i)) (N (.three ()))
      (Tile.disagree (fun a => Tile.fuse (word T S a)) (Tile.last G P (word S T) i)) := by
  change 32*event v (M (.three i)) (N .one) (Tile.disagree S.seed (Tile.col G P (word S T) i)) +
    49*event v (M (.three i)) (N .two) (Tile.disagree T.spin (Tile.col G P (word S T) i)) +
    48*event v (M (.three i)) (N (.three ()))
      (Tile.disagree (fun a => Tile.fuse (word T S a)) (Tile.last G P (word S T) i)) +
    66*event v (M (.three i)) (N .ask) (fun _ _ => false) +
    28*event v (M (.three i)) (N .mirror) (fun _ _ => false) +
    11*(∑ j : Fin 3, event v (M (.three i)) (N (.ref j)) (fun _ _ => false)) = _
  simp only [unused,sum_const_zero,mul_zero,add_zero]

omit [Fintype Q] [Fintype W] [Fintype I] [Fintype O] [Fintype C] in
/-- Collect column contributions for the joint question. -/
lemma column3 : columns (fee T S G P v M N) .ask =
    32*event v (M .ask) (N .one) (Panel.testD T) +
    28*event v (M .ask) (N .mirror) (Panel.testM T) +
    11*(∑ i, event v (M .ask) (N (.ref i)) (Panel.testJ T i)) := by
  change 32*event v (M .ask) (N .one) (Panel.testD T) +
    49*event v (M .ask) (N .two) (fun _ _ => false) +
    48*event v (M .ask) (N (.three ())) (fun _ _ => false) +
    66*event v (M .ask) (N .ask) (fun _ _ => false) +
    28*event v (M .ask) (N .mirror) (Panel.testM T) +
    11*(∑ i, event v (M .ask) (N (.ref i)) (Panel.testJ T i)) = _
  simp only [unused,mul_zero,add_zero]

omit [Fintype Q] [Fintype W] [Fintype I] [Fintype O] [Fintype C] in
/-- Collect column contributions for the mirror question. -/
lemma column4 : columns (fee T S G P v M N) .mirror =
    66*event v (M .mirror) (N .ask) (fun a b => Panel.testM S b a) := by
  change 32*event v (M .mirror) (N .one) (fun _ _ => false) +
    49*event v (M .mirror) (N .two) (fun _ _ => false) +
    48*event v (M .mirror) (N (.three ())) (fun _ _ => false) +
    66*event v (M .mirror) (N .ask) (fun a b => Panel.testM S b a) +
    28*event v (M .mirror) (N .mirror) (fun _ _ => false) +
    11*(∑ j : Fin 3, event v (M .mirror) (N (.ref j)) (fun _ _ => false)) = _
  simp only [unused,sum_const_zero,mul_zero,add_zero,zero_add]

omit [Fintype Q] [Fintype W] [Fintype I] [Fintype O] [Fintype C] in
/-- Collect column contributions for a reference question. -/
lemma column5 (i : Fin 3) : columns (fee T S G P v M N) (.ref i) =
    49*event v (M (.ref i)) (N .two) (fun a b => Panel.testX S i b a) +
    66*event v (M (.ref i)) (N .ask) (fun a b => Panel.testJ S i b a) := by
  change 32*event v (M (.ref i)) (N .one) (fun _ _ => false) +
    49*event v (M (.ref i)) (N .two) (fun a b => Panel.testX S i b a) +
    48*event v (M (.ref i)) (N (.three ())) (fun _ _ => false) +
    66*event v (M (.ref i)) (N .ask) (fun a b => Panel.testJ S i b a) +
    28*event v (M (.ref i)) (N .mirror) (fun _ _ => false) +
    11*(∑ j : Fin 3, event v (M (.ref i)) (N (.ref j)) (fun _ _ => false)) = _
  simp only [unused,sum_const_zero,mul_zero,add_zero,zero_add]

omit [Fintype Q] [Fintype W] [Fintype I] [Fintype O] [Fintype C] in
/-- The weighted role sum equals four copies of the panel mass. -/
lemma collect :
    ordered (fee T S G P v M N) = 4*due T S G P v M N := by
  rw [pay_rows]
  simp only [column0,column1,column2,column3,column4,column5,
    Draw.add,Draw.scale,sum_add_distrib,← mul_sum]
  simp only [due,Panel.mass,Panel.squareMass,Panel.amountA,Panel.amountB,Panel.score,
    Panel.localA,Panel.localB,Panel.Charges.due,Panel.normal,Panel.inverse,
    Tile.e12,Tile.e13,Tile.e21,Tile.e23,Tile.e31,Tile.e32,Tile.e33,board,word]
  ring

end

/-! sec:packed. From the prompt identity to the independent free letter gap. -/
variable (d : Fiber P.twist T.ask T.scheme) (e : Fiber P.twist S.ask S.scheme)
    {δ : ℝ} (X : Alice → Projectors A ι) (Y : Bob → Projectors B κ)

include d e in
/-- Lower bound the normalized weighted loss for fixed aliases. -/
lemma fixed_lower (h : Prior T.ask S.ask T.report S.report δ) :
    δ/4900*N₂ v ≤ ordered (fee T S G P v M N) / (1024*256) := by
  rw [collect]
  have a : δ/4900*N₂ v ≤ due T S G P v M N / 65536 :=
    Panel.raw T S (board M N) v (M .ask) (N .ask) (N .mirror) (M .mirror)
      (fun i => N (.ref i)) (fun i => M (.ref i)) G P d e h
  linarith only [a]

/-- Rejection event for the actual pair of questions. -/
def actual (x : Alice) (y : Bob) :=
  event v (X x) (Y y) (bad T S G P x.1 y.1)

omit [Fintype Q] [Fintype W] [Fintype I] [Fintype O] [Fintype C] in
/-- Compute the free game loss as a uniform mean of the rejection events. -/
lemma bookkeeping :
    GapFormal.loss (game T S G P) X Y v =
    (∑ x, ∑ y, actual T S G P v X Y x y) / (1024*256) := by
  simp only [GapFormal.loss,avg,Game.μ,total,actual,
    show ∀ x y, (game T S G P).w x y = 1 from fun _ _ => rfl,
    show ∀ x y, BridgeJoin.reject (game T S G P) x y = bad T S G P x.1 y.1 from
      fun x y => funext fun a => funext (reject_eq T S G P x y a),
    ← mul_sum,div_eq_inv_mul,mul_one]

include d e in
/-- Extend the lower bound to arbitrary dependence on the visible aliases. -/
lemma general (h : Prior T.ask S.ask T.report S.report δ) :
    δ/4900*N₂ v ≤ GapFormal.loss (game T S G P) X Y v := by
  rw [bookkeeping]
  obtain ⟨i,j,a⟩ := select_pair countA countB positiveA positiveB (actual T S G P v X Y)
  refine (fixed_lower T S G P v (fun x => X ⟨x,i x⟩) (fun y => Y ⟨y,j y⟩) d e h).trans ?_
  exact div_le_div_of_nonneg_right a (by norm_num)

variable [Nonempty A] [Nonempty B]

include d e in
/-- The free game's finite-dimensional gap is at least the old gap divided by 4900. -/
theorem finite (h : Prior T.ask S.ask T.report S.report δ) (b : δ ≤ 1) :
    (game T S G P).qValue ≤ 1-δ/4900 :=
  First.Slot.pvm_bound _ (by rw [total]; norm_num) (by linarith only [b])
    (fun w X Y => general T S G P w d e X Y h)

end MIPStar.GapFormal.ScalePrice.Tableau
