import Connes.GapFormal.MenuRule

/-! sec:packed. A uniform finite codomain for all prompt comparisons. -/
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

variable {Q W V I O A B C : Type} [Fintype Q] [Fintype W] [Fintype I] [Fintype O]
    [AddCommGroup V] [Fintype V] [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq Q] [DecidableEq W] [DecidableEq V]
    [DecidableEq I] [DecidableEq O] [DecidableEq C]
    (T : Face Q V I C A B) (S : Face W V O C B A)
variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Module F V]
    (G : Design F V) (P : Pairing F V)

/-- Represent nonrejection by equality of two finite summaries (sec:packed). -/
def Equivalent (test : A → B → Bool) : Prop :=
  ∃ (l : A → A → Bool) (r : B → A → Bool), ∀ a b, test a b = false ↔ l a = r b

omit [Fintype A] [Fintype B] in
/-- Encode an ordinary comparison (sec:packed). -/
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
/-- Encode a comparison with the arguments reversed (sec:packed). -/
lemma revCode {E : Type} [DecidableEq E] (r : B → E) (l : A → E) :
    Equivalent (fun a b => decide (r b ≠ l a)) := by
  simp_rw [@ne_comm E (r _) (l _)]
  exact code l r

omit [Fintype A] [Fintype B] in
/-- Encode an unused prompt pair by constant summaries (sec:packed). -/
lemma ignore : Equivalent (fun (_ : A) (_ : B) => false) :=
  ⟨fun _ _ => false,fun _ _ => false,fun _ _ => by simp⟩

omit [Fintype A] [Fintype B] in
/-- Encode vector disagreement as a comparison (sec:packed). -/
lemma tilecode {E : Type} (l : A → E) (r : B → E) :
    Equivalent (Tile.disagree l r) := by
  have e : Tile.disagree l r = (fun a b => mismatch (l a) (r b)) := by
    funext a b
    simp [Tile.disagree,mismatch]
  rw [e]
  exact code _ _

omit [Fintype Q] [Fintype W] [Fintype I] [Fintype O] [Fintype A] [Fintype B] [Fintype C] in
/-- Find a finite comparison code for every pair of roles (sec:packed). -/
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
/-- The free game has a common finite comparison alphabet (sec:packed). -/
theorem comparison : Comparison (game T S G P) := by
  choose l r w using coded T S G P
  refine ⟨A → Bool,inferInstance,fun x y => l x.1 y.1,fun x y => r x.1 y.1,?_⟩
  intro x y a b
  simp only [game,Bool.not_eq_true',w]

#print axioms comparison
end MIPStar.GapFormal.ScalePrice.Tableau
