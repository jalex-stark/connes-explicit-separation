import Connes.HalfGap.Base
import Connes.HalfGap.Game.CastSides
import Connes.HalfGap.Game.ChipPattern
import Connes.HalfGap.Game.ChipProducts
import Connes.HalfGap.Game.ChipRow
import Connes.HalfGap.Game.Condition
import Connes.HalfGap.Game.DeskRead
import Connes.HalfGap.Game.FieldFee
import Connes.HalfGap.Game.FolioJoint
import Connes.HalfGap.Game.LogCosts
import Connes.HalfGap.Game.MinorFlags
import Connes.HalfGap.Game.PanelBound
import Connes.HalfGap.Game.Size
import Connes.HalfGap.Game.SlotBits
import Connes.HalfGap.Game.Splice
import Connes.HalfGap.Game.TileMask
import Connes.HalfGap.Lemmas.FlagBounds
import Connes.HalfGap.Lemmas.Samples

/-! Widths of all comparison strips and what must be read in each role. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Loom
open Finset Chip ScalePrice
open ScalePrice.Feed (Width)
open ScalePrice.First.Slot (Side)
open MIPStar.GapFormal.HalfGap.Feed (Query Board Reply Receipt J Front Raw Book plan)
open ScalePrice.Tableau (Role)
open MIPStar.GapFormal.HalfGap.Tableau (AKey BKey Alice Bob across)
open scoped Classical
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F K X Y L : Type} [Field F] {a : Bank F X} {b : Bank F Y}

lemma slots : Fintype.card J = 16934 := Fintype.card_fin _

section
variable [Fintype F]
omit [Field F]

lemma query : Width F (Query F) (878*16934) := Feed.prompt.vec slots

lemma reply : Width F (Reply F) (460*16934) := Feed.answer.vec slots

lemma receipt : Width F (Receipt F) (3*16934) := Feed.receipt.vec slots

lemma label : Width F (Query F × Board F) (1915*16934) := query.pair Feed.board

lemma word : Width F (Board F × Board F) (2074*16934) := Feed.board.pair Feed.board
end

def quads {L : Type} : Role L → ℕ
  | .one => 1836
  | _ => 0
variable [Fintype F] [CharP F 2] [Algebra (ZMod 2) F] (w : Front F)

/-- The reference query stores its preceding outputs. -/
def trim (i : Side) (k : Role L) (u : Raw F) : Raw F :=
  match k with
  | .ref j => ((u.1.1,(plan w.d i).head j u.1.2.1,u.1.2.2),u.2)
  | _ => u

/-- Fields used in the merged square and data check. The data answer is for the old player on the
opposite side (sec:packed). -/
def FirstRow (i : Side) (a : Bank F X) (z : X → Raw F) :=
  View a (fun x => (z x).1.1) ∧ View a (fun x => (z x).2) ∧
  View a (fun x => (plan w.d i).ask (z x).1.1.1) ∧
  View a (fun x => w.read i (z x).1.1.1 (z x).2)

def RefRow (i : Side) (j : Fin 3) (a : Bank F X) (z : X → Raw F) :=
  View a (fun x => (z x).1.2.1) ∧
  View a (fun x => w.p.pull ((plan w.d i).piece j) (z x).1.2.2) ∧
  View a (fun x => w.p.pull ((plan w.d i).cut j (z x).1.2.1) (z x).1.2.2)

/-- All uses of a single local answer across all possible remote prompts. The side argument
identifies the old data and reference orientation (sec:packed). -/
def Ready (i : Side) (k : Role L) (a : Bank F X) (z : X → Raw F) : Prop :=
  match k with
  | .one => FirstRow w i a z
  | .two | .three _ => View a (fun x => (z x).1.1)
  | .ask => View a (fun x => (z x).1.2) ∧ View a (fun x => (z x).2)
  | .mirror => View a (fun x => (z x).1.2)
  | .ref j => RefRow w i j a z

/-- All active answer components must be accessible under arbitrary reindexing (sec:packed). -/

def Fits (i : Side) (k : Role L) :=
  ∃ l : Parcel F (Raw F) (cells k * 16934) (pairs k * 16934) (quads k * 16934),
    ∀ {T : Type} {c : Bank F T} {z : T → Raw F},
      l.Has c z → Ready w i k c (fun x => trim w i k (z x))
end MIPStar.GapFormal.HalfGap.Loom
end

/-! Single-cell roles and restricted character roles. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Loom
open Finset Chip ScalePrice
open ScalePrice.Feed (Width)
open ScalePrice.First.Slot (Side)
open MIPStar.GapFormal.HalfGap.Feed (Query Board Reply Receipt J Front Raw Book plan)
open ScalePrice.Tableau (Role)
open MIPStar.GapFormal.HalfGap.Tableau (AKey BKey Alice Bob across)
open scoped Classical
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F K X Y L : Type} [Field F] {a : Bank F X} {b : Bank F Y}
variable [Fintype F] [CharP F 2] [Algebra (ZMod 2) F] (w : Front F)
variable (i : Side)

/-- The second square role fits the common width allowance (sec:packed). -/
lemma second : Fits w i (.two : Role L) := by
  let p (u : Raw F) := u.1.1
  have h : Function.Surjective p := fun v => ⟨((v,0),0),rfl⟩
  refine ⟨(Input.fields word).parcel.project p h le_rfl (Nat.zero_le _) (Nat.zero_le _),?_⟩
  intro T c z hz
  exact (Input.full_fields word).get (u:=fun x => p (z x)) hz

/-- Each third role uses the same allowance as the second (sec:packed). -/
lemma third (l : L) : Fits w i (.three l) := second (L:=L) w i

/-- The joint prompt fits with its paired data (sec:packed). -/
lemma joint : Fits w i (.ask : Role L) := by
  let p (u : Raw F) := (u.1.2,u.2)
  have h : Function.Surjective p := fun v => ⟨((0,v.1),v.2),rfl⟩
  have k : Width F ((Query F × Board F) × Reply F) (2375*16934) := label.pair reply
  refine ⟨(Input.fields k).parcel.project p h le_rfl (Nat.zero_le _) (Nat.zero_le _),?_⟩
  intro T c z hz
  have f := (Input.full_fields k).get (u:=fun x => p (z x)) hz
  exact ⟨f.fst,f.snd⟩

/-- The mirror prompt fits the common allowance (sec:packed). -/
lemma mirror : Fits w i (.mirror : Role L) := by
  let p (u : Raw F) := u.1.2
  have h : Function.Surjective p := fun v => ⟨((0,v),0),rfl⟩
  refine ⟨(Input.fields label).parcel.project p h le_rfl (Nat.zero_le _) (Nat.zero_le _),?_⟩
  intro T c z hz
  exact (Input.full_fields label).get (u:=fun x => p (z x)) hz

lemma reference (s : w.d = Cable.booth w.e) (j : Fin 3) : Fits w i (.ref j : Role L) := by
  let p (u : Raw F) := u.1.2
  have h : Function.Surjective p := fun v => ⟨((0,v),0),rfl⟩
  have piece :
      ∃ m : Parcel F (Query F × Board F) (cells (.ref j : Role L)*16934)
        (pairs (.ref j : Role L)*16934) 0,
        ∀ {X : Type} {a : Bank F X} {z : X → Query F × Board F},
        m.Has a z → Desk.Readings w.p w.d i j a z := by
    rw [s]
    fin_cases j
    · exact Desk.assemble w.p _ (Desk.first_fits w.r w.e i)
    · exact Desk.assemble w.p _ (Desk.second_fits w.r w.e i)
    · exact Desk.assemble w.p _ (Desk.third_fits w.r w.e i)
  obtain ⟨l,k⟩ := piece
  refine ⟨l.project p h le_rfl le_rfl (Nat.zero_le _),?_⟩
  intro T c z hz
  exact k (a:=c) (z:=fun x => p (z x)) hz
end MIPStar.GapFormal.HalfGap.Loom
end

/-! Counters and access for every local role, including the spin in the data role. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Loom
open Finset Chip ScalePrice
open ScalePrice.Feed (Width)
open ScalePrice.First.Slot (Side)
open MIPStar.GapFormal.HalfGap.Feed (Query Board Reply Receipt J Front Raw Book plan)
open ScalePrice.Tableau (Role)
open MIPStar.GapFormal.HalfGap.Tableau (AKey BKey Alice Bob across)
open scoped Classical
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F K X Y L : Type} [Field F] {a : Bank F X} {b : Bank F Y}
variable [Fintype F] [CharP F 2] [Algebra (ZMod 2) F] (w : Front F)
variable (i : Side)

/-- Transpose the per-slot array while keeping the first character as data seed (sec:packed). -/
def arrange (u : Raw F) : (J → Cable.Data F) × Board F :=
  (fun j => (u.1.1.1 j,u.2 j),u.1.1.2)

omit [Fintype F] [CharP F 2] [Algebra (ZMod 2) F] in
/-- Every old slot array can be put in the chosen order (sec:packed). -/
lemma arranged : Function.Surjective (arrange (F:=F)) :=
  fun y => ⟨(((fun j => (y.1 j).1,y.2),0),fun j => (y.1 j).2),rfl⟩
variable {l : Parcel F (Cable.Data F) 23553 10654 1836} {z : X → Raw F}

/-- Read both the old question and the accepted data from the arranged slots (sec:packed). -/
lemma observe (d : w.d = Cable.booth w.e) (k : Cable.Observations w.r w.e i w.c l.bank)
    (h : (Parcel.vec J l).Has a (fun x => (arrange (z x)).1)) :
    View a (fun x => (plan w.d i).ask (z x).1.1.1) ∧
    View a (fun x => w.read i (z x).1.1.1 (z x).2) := by
  unfold Front.read
  rw [d]
  constructor
  · apply View.array
    intro j
    let f (x : X) := (arrange (z x)).1 j
    have e := (k.1.pull f).mono (Parcel.vec_at l h j)
    exact e
  · apply View.array
    intro j
    let f (x : X) := (arrange (z x)).1 j
    exact (k.2.pull f).mono (Parcel.vec_at l h j)

lemma first (d : w.d = Cable.booth w.e) : Fits w i (.one : Role L) := by
  obtain ⟨l,f,k⟩ := Cable.available w.r w.e i w.c w.G.q
  let r := (Parcel.vec J l).prod (Input.fields Feed.board).parcel
  refine ⟨r.project arrange arranged (by rw [slots,cells]; decide)
    (by rw [slots,pairs]; decide) (by rw [slots,quads]),?_⟩
  intro T c z hz
  have e : r.Has c (fun x => arrange (z x)) := hz
  have g := (Input.full_fields Feed.board).get (u:=fun x => (arrange (z x)).2) e.snd
  have u : View c (fun x => (arrange (z x)).1) :=
    View.array fun j => (f.pull _).mono (Parcel.vec_at l e.fst j)
  have v : View c (fun x => (z x).1.1.1) := View.array fun j => (u.atIndex j).fst
  exact ⟨v.pair g,View.array fun j => (u.atIndex j).snd,observe w i d k e.fst⟩

/-- All six field budgets are attainable by legal cubic records (sec:packed). -/
theorem per_role (d : w.d = Cable.booth w.e) (k : Role L) : Fits w i k := by
  cases k with
  | one => exact first w i d
  | two => exact second w i
  | three j => exact third w i j
  | ask => exact joint w i
  | mirror => exact mirror w i
  | ref j => exact reference w i d j

end MIPStar.GapFormal.HalfGap.Loom
end

/-! Local comparisons at most two full board widths per slot. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Loom
open Finset Chip ScalePrice
open ScalePrice.Feed (Width)
open ScalePrice.First.Slot (Side)
open MIPStar.GapFormal.HalfGap.Feed (Query Board Reply Receipt J Front Raw Book plan)
open ScalePrice.Tableau (Role)
open MIPStar.GapFormal.HalfGap.Tableau (AKey BKey Alice Bob across)
open scoped Classical
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F K X Y L : Type} [Field F] {a : Bank F X} {b : Bank F Y}

section
variable {I R : Type} {u : X → I → F} (p : I ↪ R)

/-- Exterior coordinates of all summary and residual rows are zero (sec:packed). -/
def pad (p : I ↪ R) (u : I → F) : R → F := Function.extend p u 0

/-- Padding preserves each occupied coordinate (sec:packed). -/
lemma padded (u : I → F) (i : I) : pad p u (p i) = u i :=
  p.injective.extend_apply u 0 i

/-- Two padded vectors coincide exactly when their inputs coincide (sec:packed). -/
lemma equal (u v : I → F) : pad p u = pad p v ↔ u = v := by
  constructor
  · intro h
    exact funext fun i => (padded p u i).symm.trans ((congrFun h (p i)).trans (padded p v i))
  · exact congrArg (pad p)

/-- Unoccupied coordinates are zero (sec:packed). -/
lemma exterior (u : I → F) (r : R) (h : ¬∃ i, p i = r) : pad p u r = 0 :=
  Function.extend_apply' (f:=p) u (0 : R → F) r h

/-- Padding preserves visibility in the bank (sec:packed). -/
lemma pad_seen [Fintype R] (h : ∀ i, Seen a (fun x => u x i)) :
    View a (fun x => pad p (u x)) := by
  apply View.fields
  intro r
  by_cases k : ∃ i, p i = r
  · obtain ⟨i,rfl⟩ := k
    exact (h i).congr fun x => (padded p (u x) i).symm
  · exact (Seen.const 0).congr fun x => (exterior p (u x) r k).symm
end

section

/-- Coordinates available for a single comparison (sec:packed). -/
abbrev Lane := Fin (2074*16934)

/-- One common comparison row for a pair of prompts. It is allowed to depend on both addresses,
while each answer uses only its local record (sec:packed). -/
def Match (a : Bank F X) (b : Bank F Y) (q : X → Y → Bool) :=
  ∃ u : X → Lane → F, ∃ v : Y → Lane → F,
    View a u ∧ View b v ∧ ∀ x y, q x y = false ↔ u x = v y

/-- Transpose a mismatch test and exchange its two banks (sec:packed). -/
lemma Match.flip {q : X → Y → Bool} (h : Match a b q) :
    Match b a (fun y x => q x y) := by
  obtain ⟨u,v,f,g,k⟩ := h
  exact ⟨v,u,g,f,fun y x => (k x y).trans eq_comm⟩

/-- Represent unconditional agreement by constant summaries (sec:packed). -/
lemma trivial_match : Match a b (fun _ _ => false) :=
  ⟨fun _ => 0,fun _ => 0,View.const _,View.const _,fun _ _ => iff_of_true rfl rfl⟩
variable {A : Type} [AddCommGroup A] [Module F A] [Fintype F] [Fintype A]
    [DecidableEq A] {n : ℕ} {u : X → A} {v : Y → A}

/-- Compare two visible vectors by equality of padded coordinates (sec:packed). -/
lemma compare (s : Width F A n) (k : n ≤ 2074*16934) (h : View a u) (g : View b v) :
    Match a b (fun x y => decide (u x ≠ v y)) := by
  let e := coords s
  let p : Fin n ↪ Lane := Fin.castLEEmb k
  refine ⟨fun x => pad p (e (u x)),fun y => pad p (e (v y)),?_,?_,?_⟩
  · exact pad_seen p fun i => ((h.linear e.toLinearMap).atIndex i).seen
  · exact pad_seen p fun i => ((g.linear e.toLinearMap).atIndex i).seen
  intro x y
  rw [decide_eq_false_iff_not,not_not,equal,e.injective.eq_iff]
end

section
variable [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
    (w : Front F)
variable {u : X → Raw F} {v : Y → Raw F}

/-- Orientation of the local joint sampler (sec:packed). -/
def face (i : Side) := StagePlay.face w.p (plan w.d i) (w.read i)

/-- The joint view exposes the label and the reply (sec:packed). -/
def Joint (a : Bank F X) (u : X → Raw F) :=
  View a (fun x => (u x).1.2) ∧ View a (fun x => (u x).2)
open Connes.Dinur.BridgeHybrid (mismatch)

omit [CharP F 2] [Algebra (ZMod 2) F] in
/-- Reduce a test to equality of two visible summaries of bounded width (sec:packed). -/
lemma check {A : Type} [AddCommGroup A] [Module F A] [Fintype A]
    {n : ℕ} {s : X → A} {t : Y → A} (h : Width F A n) (k : n ≤ 2074*16934)
    (l : View a s) (r : View b t) {q : X → Y → Bool}
    (e : ∀ x y, q x y = false ↔ s x = t y) : Match a b q := by
  obtain ⟨m,n,u,v,f⟩ := compare h k l r
  exact ⟨m,n,u,v,fun x y => (e x y).trans (by
    simpa only [decide_eq_false_iff_not,not_not] using f x y)⟩

/-- Compare the board character and receipt between the two first rows (sec:packed). -/
lemma eleven (h : FirstRow w true a u) (g : FirstRow w false b v) :
    Match a b (fun x y => Panel.test11 (face w false) (face w true) (u x) (v y)) := by
  refine check (Feed.board.pair receipt) (by decide)
    (h.1.fst.pair h.2.2.2) (g.1.fst.pair g.2.2.2) ?_
  intro x y
  simp only [Panel.test11,Passage.disagree,mismatch,decide_eq_false_iff_not,not_not]
  rfl

/-- Compare the prompt and reply against the joint data (sec:packed). -/
lemma data (i : Side) (h : Joint a u) (g : FirstRow w i b v) :
    Match a b (fun x y => Panel.testD (face w i) (u x) (v y)) := by
  exact compare (query.pair reply) (by decide) (h.1.fst.pair h.2) (g.2.2.1.pair g.2.1)

/-- Compare the visible labels for the mirror test (sec:packed). -/
lemma reflect (i : Side) (h : Joint a u) (g : View b (fun y => (v y).1.2)) :
    Match a b (fun x y => Panel.testM (face w i) (u x) (v y)) := by
  refine check label (by decide) h.1 g ?_
  intro x y
  simp only [Panel.testM,mismatch,decide_eq_false_iff_not,not_not]
  rfl
end

section
variable [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
    (w : Front F)
variable {u : X → Raw F} {v : Y → Raw F}

omit [CharP F 2] [Algebra (ZMod 2) F] in
/-- Express disagreement on a square tile by a single comparison (sec:packed). -/
lemma tile {s : X → Board F} {t : Y → Board F} (h : View a s) (k : View b t) :
    Match a b (Tile.disagree s t) := by
  refine check Feed.board (by decide) h k ?_
  simp only [Tile.disagree,decide_eq_false_iff_not,not_not,implies_true]

omit [CharP F 2] [Algebra (ZMod 2) F] [Fintype F] in
/-- Read the fused character from the first row (sec:packed). -/
lemma fused (h : View a (fun x => (u x).1.1)) :
    View a (fun x => Tile.fuse (u x).1.1) :=
  h.fst.add h.snd

/-- Read the joint character of the chosen plane (sec:packed). -/
lemma column (i : Incidence.Label) (g : View b (fun y => (v y).1.1)) :
    View b (fun y => (w.G.plane w.p i).joint (v y).1.1) :=
  g.linear (w.G.plane w.p i).joint

/-- Read the last square summary from its two character components (sec:packed). -/
lemma last (i : Incidence.Label) (g : View b (fun y => (v y).1.1)) :
    View b (fun y => (w.G.plane w.p i).offset + (w.G.plane w.p i).joint (v y).1.1) :=
  (View.const _).add (column w i g)

end
end MIPStar.GapFormal.HalfGap.Loom
end

/-! Both orientations use the same bounded comparison width at each position. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Loom
open Finset Chip ScalePrice
open ScalePrice.Feed (Width)
open ScalePrice.First.Slot (Side)
open MIPStar.GapFormal.HalfGap.Feed (Query Board Reply Receipt J Front Raw Book plan)
open ScalePrice.Tableau (Role)
open MIPStar.GapFormal.HalfGap.Tableau (AKey BKey Alice Bob across)
open scoped Classical
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F K X Y L : Type} [Field F] {a : Bank F X} {b : Bank F Y}

section
variable [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
    (w : Front F)
variable {u : X → Raw F} {v : Y → Raw F}
open Connes.Dinur.BridgeHybrid (mismatch)
variable (i : Side) (j : Fin 3)

/-- Read any requested head of the plan (sec:packing). -/
lemma heads {z : X → Query F} (h : View a z) :
    View a (fun x => (plan w.d i).head j (z x)) := by
  apply View.array
  intro k
  have t := h.atIndex k
  fin_cases j
  · exact (t.fst.fst.pair (View.const 0)).pair (View.const 0)
  · exact t.fst.pair (View.const 0)
  · exact t.fst.pair (t.snd.fst.pair (View.const 0))

/-- Represent the joint tag check as a comparison (sec:packing). -/
lemma tag (h : Joint a u) (g : RefRow w i j b v) :
    Match a b (fun x y => Panel.testJ (face w i) j (u x) (v y)) := by
  refine check label (by decide)
    ((heads w i j h.1.fst).pair (h.1.snd.linear (w.p.pull ((plan w.d i).piece j))))
    (g.1.pair g.2.2) ?_
  intro x y
  simp only [Panel.testJ,Travel.checkJ,mismatch,decide_eq_false_iff_not,not_not]
  rfl

/-- Represent the reference block check as a comparison (sec:packing). -/
lemma block (h : View a (fun x => (u x).1.1)) (g : RefRow w i j b v) :
    Match a b (fun x y => Panel.testX (face w i) j (u x) (v y)) := by
  refine check Feed.board (by decide)
    (h.snd.linear (w.p.pull ((plan w.d i).piece j)))
    g.2.1 ?_
  intro x y
  simp only [Panel.testX,Travel.checkX,mismatch,decide_eq_false_iff_not,not_not]
  rfl
end

section
variable [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
    (w : Front F)
variable {u : X → Raw F} {v : Y → Raw F}

/-- Mismatch predicate for the two orientations of the tableau (sec:packed). -/
def test := Tableau.bad (face w false) (face w true) w.G w.p

/-- Represent all tests with the first role on the left (sec:packed). -/
lemma top (k : BKey) (h : FirstRow w true a u) (g : Ready w false k b v) :
    Match a b (fun x y => test w .one k (u x) (v y)) := by
  cases k with
  | one =>
    have p : test w .one .one = Panel.test11 (face w false) (face w true) := rfl
    rw [p]
    exact eleven w (v:=v) h g
  | two => exact tile h.1.snd (View.fst g)
  | three j => exact tile (fused (u:=u) h.1) (View.fst g)
  | ask => exact (data w true (u:=v) g h).flip
  | mirror => exact trivial_match
  | ref j => exact trivial_match

/-- Represent all tests with the second role on the left (sec:packed). -/
lemma middle (k : BKey) (h : View a (fun x => (u x).1.1)) (g : Ready w false k b v) :
    Match a b (fun x y => test w .two k (u x) (v y)) := by
  cases k with
  | one => exact tile h.fst g.1.snd
  | two => exact trivial_match
  | three j => exact tile (fused (u:=u) h) (View.snd g)
  | ask => exact trivial_match
  | mirror => exact trivial_match
  | ref j => exact block w false j (u:=u) (v:=v) h g
end

section
variable [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
    (w : Front F)
variable {u : X → Raw F} {v : Y → Raw F}

/-- Represent all tests with a third role on the left (sec:packed). -/
lemma bottom (i : Incidence.Label) (k : BKey) (h : View a (fun x => (u x).1.1))
    (g : Ready w false k b v) :
    Match a b (fun x y => test w (.three i) k (u x) (v y)) := by
  cases k with
  | one => exact tile h.fst (column w i (v:=v) g.1)
  | two => exact tile h.snd (column w i (v:=v) g)
  | three j => exact tile (fused (u:=u) h) (last w i (v:=v) g)
  | ask => exact trivial_match
  | mirror => exact trivial_match
  | ref j => exact trivial_match

/-- Represent all tests with the joint role on the left (sec:packed). -/
lemma ask (k : BKey) (h : Joint a u) (g : Ready w false k b v) :
    Match a b (fun x y => test w .ask k (u x) (v y)) := by
  cases k with
  | one => exact data w false (v:=v) h g
  | two => exact trivial_match
  | three j => exact trivial_match
  | ask => exact trivial_match
  | mirror =>
    have p : test w .ask .mirror = Panel.testM (face w false) := rfl
    rw [p]
    exact reflect w false (v:=v) h g
  | ref j =>
    have p : test w .ask (.ref j) = Panel.testJ (face w false) j := rfl
    rw [p]
    exact tag w false j (v:=v) h g
end

section
variable [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
    (w : Front F)
variable {u : X → Raw F} {v : Y → Raw F}

/-- Represent all tests with the mirror role on the left (sec:packed). -/
lemma echo (k : BKey) (h : View a (fun x => (u x).1.2)) (g : Ready w false k b v) :
    Match a b (fun x y => test w .mirror k (u x) (v y)) := by
  cases k with
  | ask =>
    have p : test w .mirror .ask = (fun a b => Panel.testM (face w true) b a) := rfl
    rw [p]
    exact (reflect w true (u:=v) (v:=u) g h).flip
  | _ => exact trivial_match

/-- Represent all tests with a reference role on the left (sec:packed). -/
lemma ref (i : Fin 3) (k : BKey) (h : RefRow w true i a u) (g : Ready w false k b v) :
    Match a b (fun x y => test w (.ref i) k (u x) (v y)) := by
  cases k with
  | two =>
    have p : test w (.ref i) .two = (fun a b => Panel.testX (face w true) i b a) := rfl
    rw [p]
    exact (block w true i (u:=v) g h).flip
  | ask =>
    have p : test w (.ref i) .ask = (fun a b => Panel.testJ (face w true) i b a) := rfl
    rw [p]
    exact (tag w true i (u:=v) g h).flip
  | _ => exact trivial_match

/-- Both endpoints compute their own leaf of exactly the test selected on this pair (sec:packed). -/
theorem paired (j : AKey) (k : BKey) (h : Ready w true j a u) (g : Ready w false k b v) :
    Match a b (fun x y => test w j k (u x) (v y)) := by
  cases j with
  | one => exact top w k (u:=u) h g
  | two => exact middle w k (u:=u) h g
  | three i => exact bottom w i k (u:=u) h g
  | ask => exact ask w k (u:=u) h g
  | mirror => exact echo w k (u:=u) h g
  | ref i => exact ref w i k (u:=u) h g
end
end MIPStar.GapFormal.HalfGap.Loom
end

/-! Canonical reference labels preserve all successful local comparisons. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Loom
open Finset Chip ScalePrice
open ScalePrice.Feed (Width)
open ScalePrice.First.Slot (Side)
open MIPStar.GapFormal.HalfGap.Feed (Query Board Reply Receipt J Front Raw Book plan)
open ScalePrice.Tableau (Role)
open MIPStar.GapFormal.HalfGap.Tableau (AKey BKey Alice Bob across)
open scoped Classical
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F K X Y L : Type} [Field F] {a : Bank F X} {b : Bank F Y}
variable [Fintype F] [CharP F 2] [Algebra (ZMod 2) F] (w : Front F)
open Connes.Dinur.BridgeHybrid (mismatch)

omit [Fintype F] [CharP F 2] [Algebra (ZMod 2) F] in
lemma twice (d : Feed.Control F) (i : Side) (j : Fin 3) (q : Query F) :
    (plan d i).head j ((plan d i).head j q) = (plan d i).head j q := by
  funext k
  fin_cases j <;> rfl

lemma fixed (i : Side) (j : Fin 3) (u v : Raw F)
    (h : Panel.testJ (face w i) j u v = false) :
    trim w i (.ref j : Role L) v = v := by
  simp only [Panel.testJ,Travel.checkJ,mismatch,decide_eq_false_iff_not,not_not] at h
  have t : (plan w.d i).head j u.1.2.1 = v.1.2.1 := congrArg Prod.fst h
  have k : (plan w.d i).head j v.1.2.1 = v.1.2.1 := by rw [← t,twice]
  rw [trim,k]

/-- The only tests that read a reference query also require it to equal a prefix. -/
lemma trim_ok (j : AKey) (k : BKey) (u v : Raw F) (h : test w j k u v = false) :
    test w j k (trim w true j u) (trim w false k v) = false := by
  cases j <;> cases k <;> try exact h
  · rename_i r
    rw [fixed w false r u v h]
    exact h
  · rename_i r
    rw [fixed w true r v u h]
    exact h

end MIPStar.GapFormal.HalfGap.Loom
end
