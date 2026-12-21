import Connes.GapFormal.ReferenceSlice

/-! costpacked.tex. Sum the slice evaluations to expose a whole pulled character. -/
noncomputable section

namespace MIPStar.GapFormal.ScalePrice.Reference
open Finset Circuit First Feed
open First.Slot (Control Mode Side Prompt Geo Private Shared Pad)
open Wide (V Answer)
open First.Stage (Triple Packet Step Node)
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048

variable {F X I : Type} [Field F] {a b : Bank F X}
open Module (Dual)
open Wiring (Kind kind)
open Incidence (Pairing)

variable (P : Pairing F (Board F)) {v : X → Board F}
variable {u : X → Query F} (i : Side) (j : Fin 3)

section

/-- Combine the local evaluations into the full pulled character (sec:packed). -/
lemma pulled (d : Control F)
    (h : ∀ k, Applied a (slice P v k) (fun x => (one d i).cut j (u x k))) :
    View a (fun x => P.pull ((plan d i).cut j (u x)) (v x)) := by
  intro l
  let z := P.form.symm l
  let w (x : X) := (plan d i).cut j (u x) z
  have g (k : J) := h k (z k)
  have t := Seen.sum (u:=fun k x => slice P v k x (w x k)) g
  refine t.congr fun x => ?_
  exact (rejoin P (w x) x).trans (evaluate P _ _ _).symm

variable [Fintype F] [Algebra (ZMod 2) F] [CharP F 2] (e : Frame F) (r : Root F)

include r in
/-- Attach the character to the reference prompt at the summed cost of all copies (sec:packed). -/
lemma attach (h : (Input.vec J (prompt e)).Has a u) (g : View a v) :
    Can a (65536 * 13702)
      (fun b => View b (fun x => P.pull ((plan (switches e) i).cut j (u x)) (v x))) := by
  have step (k : J) : Can a 13702 (fun b =>
      Applied b (slice P v k) (fun x => (one (switches e) i).cut j (u x k))) := by
    have hq := Input.vec_at (prompt e) h k
    refine (selectors e r hq).seq (n:=2836*4) fun b hb m => ?_
    have gx := ((full e).get hq).snd.fst.fst
    exact cut r (switches e) i j ((slice_known P g k).mono hb) m (gx.mono hb)
  have s := Can.each (R:=fun k b =>
    Applied b (slice P v k) (fun x => (one (switches e) i).cut j (u x k))) step
  have nk : Fintype.card J = 65536 := Fintype.card_fin 65536
  rw [nk] at s
  exact s.map fun _ _ t => pulled P i j (switches e) t

end

/-! A complete reference input including its pulled character (sec:packed). -/
variable [Fintype F] [Algebra (ZMod 2) F] [CharP F 2] (e : Frame F) (r : Root F)

/-- Input layout for a query paired with a board character. -/
def label : Input F (Query F × Board F) (Fintype.card J * 934 + 176947200) :=
  (Input.vec J (prompt e)).prod (Input.fields Width.board)

omit [CharP F 2] in
/-- This layout exposes every field of the reference label. -/
lemma label_full : (label e).Full :=
  (full e).vec.prod (Input.full_fields Width.board)

include r in
/-- One of the three block references, for a specified side of the old game. -/
theorem reference_input :
    ∃ l : Input F (Query F × Board F) (20120*65536), l.Full ∧
      View l.bank (fun x => P.pull ((plan (switches e) i).cut j x.1) x.2) := by
  have f : View (label e).bank id := label_full e
  have s := attach P i j e r (label e).has.fst f.snd
  obtain ⟨b,h,k,t,w⟩ := s.run (label e).legal
  have p : b.count ≤ 20120*65536 := by
    refine k.trans ((Nat.add_le_add_right (label e).count _).trans ?_)
    have nk : Fintype.card J = 65536 := Fintype.card_fin 65536
    rw [nk]
    decide
  exact ⟨⟨b,h,p⟩,f.mono t,w⟩

end MIPStar.GapFormal.ScalePrice.Reference

/-! Restrict storage to the fields used by the prompt (sec:packed). -/
namespace MIPStar.GapFormal.ScalePrice.Encoding
open Finset Circuit Feed First
open First.Slot (Control Side Prompt)
open Tableau (Role AKey BKey)
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048

variable {F K X Y L : Type} [Field F] {a : Bank F X} {b : Bank F Y}

section
variable {m n : ℕ} {A B : Type} (l : Input F A m)

/-- Unused fields can have arbitrary values. They contribute no cells. -/
def project (p : B → A) (k : Function.Surjective p) (h : m ≤ n) : Input F B n where
  bank := l.bank.pull p
  legal := l.legal.pull _ k
  count := l.count.trans h

/-- Read the projected input from a larger layout. -/
lemma from_project {p : B → A} {k : Function.Surjective p} {h : m ≤ n} {z : X → B}
    (r : (project l p k h).Has a z) : l.Has a (fun x => p (z x)) := r

/-- There are 65,536 old slots. -/
lemma slots : Fintype.card Feed.J = 65536 := Fintype.card_fin _

variable [Fintype F]
omit [Field F]

/-- Field width of the array of old prompts. -/
lemma query : Width F (Query F) (900*65536) := Width.prompt.vec slots
/-- Field width of the array of old answers. -/
lemma reply : Width F (Reply F) (460*65536) := Width.answer.vec slots
/-- Field width of the array of old receipts. -/
lemma receipt : Width F (Receipt F) (3*65536) := Width.receipt.vec slots
/-- Combine the query and board widths for a label. -/
lemma label : Width F (Query F × Board F) (3600*65536) := query.pair Width.board
/-- Combine the widths of two boards for a word. -/
lemma word : Width F (Board F × Board F) (5400*65536) := Width.board.pair Width.board

end

/-! Observations required of each endpoint of a position (sec:packed). -/
section
variable [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
    [Field K] [Fintype K] (w : Front F K)

/-- Fields used in the merged square and data check. The data answer is for the old player on the
opposite side. -/
def FirstRow (i : Side) (a : Bank F X) (z : X → Raw F) :=
  View a (fun x => (z x).1.1) ∧ View a (fun x => (z x).2) ∧
  View a (fun x => (plan w.d i).ask (z x).1.1.1) ∧
  View a (fun x => w.read i (z x).1.1.1 (z x).2)

/-- The raw label is needed for the block comparison, its pullback for the joint comparison. -/
def RefRow (i : Side) (j : Fin 3) (a : Bank F X) (z : X → Raw F) :=
  View a (fun x => (z x).1.2) ∧
    View a (fun x => w.p.pull ((plan w.d i).cut j (z x).1.2.1) (z x).1.2.2)

/-- All uses of a single local answer across all possible remote prompts. The side argument
identifies the old data and reference orientation. -/
def Ready (i : Side) (k : Role L) (a : Bank F X) (z : X → Raw F) : Prop :=
  match k with
  | .one => FirstRow w i a z
  | .two | .three _ => View a (fun x => (z x).1.1)
  | .ask => View a (fun x => (z x).1.2) ∧ View a (fun x => (z x).2)
  | .mirror => View a (fun x => (z x).1.2)
  | .ref j => RefRow w i j a z

/-- All active answer components must be accessible under arbitrary reindexing. -/
def Fits (i : Side) (k : Role L) :=
  ∃ l : Input F (Raw F) (Second.cost k * 65536),
    ∀ {T : Type} {c : Bank F T} {z : T → Raw F}, l.Has c z → Ready w i k c z

/-! The two plain square prompts, joint prompt and mirror prompt (sec:packed). -/
variable (i : Side)

/-- The second square role fits the common width allowance. -/
lemma second : Fits w i (.two : Role L) := by
  let p (u : Raw F) := u.1.1
  have h : Function.Surjective p := fun v => ⟨((v,0),0),rfl⟩
  refine ⟨project (Input.fields word) p h le_rfl,?_⟩
  intro T c z hz
  exact (Input.full_fields word).get (u:=fun x => p (z x)) hz

/-- Each third role uses the same allowance as the second. -/
lemma third (l : L) : Fits w i (.three l) := second (L:=L) w i

/-- The joint prompt fits with its paired data. -/
lemma joint : Fits w i (.ask : Role L) := by
  let p (u : Raw F) := (u.1.2,u.2)
  have h : Function.Surjective p := fun v => ⟨((0,v.1),v.2),rfl⟩
  have k : Width F ((Query F × Board F) × Reply F) (4060*65536) := label.pair reply
  refine ⟨project (Input.fields k) p h le_rfl,?_⟩
  intro T c z hz
  have f := (Input.full_fields k).get (u:=fun x => p (z x)) hz
  exact ⟨f.fst,f.snd⟩

/-- The mirror prompt fits the common allowance. -/
lemma mirror : Fits w i (.mirror : Role L) := by
  let p (u : Raw F) := u.1.2
  have h : Function.Surjective p := fun v => ⟨((0,v),0),rfl⟩
  refine ⟨project (Input.fields label) p h le_rfl,?_⟩
  intro T c z hz
  exact (Input.full_fields label).get (u:=fun x => p (z x)) hz

/-! The reference prompt uses the opposite joint scheme. -/

/-- Encode a reference with the opposite joint layout (sec:packed). -/
lemma reference (s : w.d = switches w.e) (j : Fin 3) : Fits w i (.ref j : Role L) := by
  let p (u : Raw F) := u.1.2
  have h : Function.Surjective p := fun v => ⟨((0,v),0),rfl⟩
  obtain ⟨l,k,f⟩ := Reference.reference_input w.p i j w.e w.r
  refine ⟨project l p h le_rfl,?_⟩
  intro T c z hz
  have t : l.Has c (fun x => p (z x)) := hz
  refine ⟨k.get t,?_⟩
  rw [s]
  exact (f.pull (fun x => p (z x))).mono t

/-! Reassemble the sampler and the old readout on all old slots (sec:packed). -/
section

/-- Transpose the per-slot array while keeping the first character as data seed. -/
def arrange (u : Raw F) : (J → Wiring.Data F) × Board F :=
  (fun j => (u.1.1.1 j,u.2 j),u.1.1.2)

omit [Fintype F] [CharP F 2] [Algebra (ZMod 2) F] in
/-- Every old slot array can be put in the chosen order. -/
lemma arranged : Function.Surjective (arrange (F:=F)) :=
  fun y => ⟨(((fun j => (y.1 j).1,y.2),0),fun j => (y.1 j).2),rfl⟩

variable {l : Input F (Wiring.Data F) 60347} {z : X → Raw F}

/-- Read both the old question and the accepted data from the arranged slots. -/
lemma observe (d : w.d = switches w.e) (k : Wiring.Observations w.r w.e w.c i l.bank)
    (h : (Input.vec J l).Has a (fun x => (arrange (z x)).1)) :
    View a (fun x => (plan w.d i).ask (z x).1.1.1) ∧
    View a (fun x => w.read i (z x).1.1.1 (z x).2) := by
  unfold Front.read
  rw [d]
  constructor
  · apply View.array
    intro j
    let f (x : X) := (arrange (z x)).1 j
    have e := (k.1.pull f).mono (Input.vec_at l h j)
    exact e.congr fun x => (actual_ask (switches w.e) i ((z x).1.1.1 j)).symm
  · apply View.array
    intro j
    let f (x : X) := (arrange (z x)).1 j
    exact (k.2.pull f).mono (Input.vec_at l h j)

end

/-! One spin plus a transposed array fits the merged prompt. -/

/-- Fit the first role by combining the slot array with the spin (sec:packed). -/
lemma first (d : w.d = switches w.e) : Fits w i (.one : Role L) := by
  obtain ⟨l,f,k⟩ := Wiring.data_input w.r w.e w.c i w.G.q
  have t : Fintype.card J * 60347 + 176947200 ≤ Second.cost (.one : Role L) * 65536 := by
    rw [slots]
    change 65536*60347+176947200 ≤ 63047*65536
    decide
  let r := (Input.vec J l).prod (Input.fields Width.board)
  refine ⟨project r arrange arranged t,?_⟩
  intro T c z hz
  have e : r.Has c (fun x => arrange (z x)) := hz
  have g := (Input.full_fields Width.board).get e.snd
  have u := (Input.Full.vec f).get e.fst
  have v : View c (fun x => (z x).1.1.1) := View.array fun j => (u.atIndex j).fst
  exact ⟨v.pair g,View.array fun j => (u.atIndex j).snd,observe w i d k e.fst⟩

/-- All six field budgets are attainable by legal cubic records (sec:packed). -/
theorem per_role (d : w.d = switches w.e) (k : Role L) : Fits w i k := by
  cases k with
  | one => exact first w i d
  | two => exact second w i
  | three j => exact third w i j
  | ask => exact joint w i
  | mirror => exact mirror w i
  | ref j => exact reference w i d j

end

/-! Embed observation vectors into the common summary row (sec:packed). -/
section
variable {I R : Type} {u : X → I → F} (p : I ↪ R)

/-- Exterior coordinates of all summary and residual rows are zero. -/
def pad (p : I ↪ R) (u : I → F) : R → F := Function.extend p u 0

/-- Padding preserves each occupied coordinate. -/
lemma padded (u : I → F) (i : I) : pad p u (p i) = u i :=
  p.injective.extend_apply u 0 i

/-- Two padded vectors coincide exactly when their inputs coincide. -/
lemma equal (u v : I → F) : pad p u = pad p v ↔ u = v := by
  constructor
  · intro h
    exact funext fun i => (padded p u i).symm.trans ((congrFun h (p i)).trans (padded p v i))
  · exact congrArg (pad p)

/-- Unoccupied coordinates are zero. -/
lemma exterior (u : I → F) (r : R) (h : ¬∃ i, p i = r) : pad p u r = 0 :=
  Function.extend_apply' (f:=p) u (0 : R → F) r h

/-- Padding preserves visibility in the bank. -/
lemma pad_seen [Fintype R] (h : ∀ i, Seen a (fun x => u x i)) :
    View a (fun x => pad p (u x)) := by
  apply View.fields
  intro r
  by_cases k : ∃ i, p i = r
  · obtain ⟨i,rfl⟩ := k
    exact (h i).congr fun x => (padded p (u x) i).symm
  · exact (Seen.const 0).congr fun x => (exterior p (u x) r k).symm

end

/-! Transmit every comparison in at most 3,600 fields per slot (sec:packed). -/
section

/-- Coordinates available for a single comparison. -/
abbrev Lane := Fin (3600*65536)

/-- One common comparison row for a pair of prompts. It is allowed to depend on both addresses,
while each answer uses only its local record. -/
def Match (a : Bank F X) (b : Bank F Y) (q : X → Y → Bool) :=
  ∃ u : X → Lane → F, ∃ v : Y → Lane → F,
    View a u ∧ View b v ∧ ∀ x y, q x y = false ↔ u x = v y

/-- Transpose a mismatch test and exchange its two banks. -/
lemma Match.flip {q : X → Y → Bool} (h : Match a b q) :
    Match b a (fun y x => q x y) := by
  obtain ⟨u,v,f,g,k⟩ := h
  exact ⟨v,u,g,f,fun y x => (k x y).trans eq_comm⟩

/-- Represent unconditional agreement by constant summaries. -/
lemma trivial_match : Match a b (fun _ _ => false) :=
  ⟨fun _ => 0,fun _ => 0,View.const _,View.const _,fun _ _ => iff_of_true rfl rfl⟩

variable {A : Type} [AddCommGroup A] [Module F A] [Fintype F] [Fintype A]
    [DecidableEq A] {n : ℕ} {u : X → A} {v : Y → A}

/-- Compare two visible vectors by equality of padded coordinates. -/
lemma compare (s : Width F A n) (k : n ≤ 3600*65536) (h : View a u) (g : View b v) :
    Match a b (fun x y => decide (u x ≠ v y)) := by
  let e := coords s
  let p : Fin n ↪ Lane := Fin.castLEEmb k
  refine ⟨fun x => pad p (e (u x)),fun y => pad p (e (v y)),?_,?_,?_⟩
  · exact pad_seen p fun i => ((h.linear e.toLinearMap).atIndex i).seen
  · exact pad_seen p fun i => ((g.linear e.toLinearMap).atIndex i).seen
  intro x y
  rw [decide_eq_false_iff_not,not_not,equal,e.injective.eq_iff]

end

/-! First-character, mirror and joint-data tests (sec:packed). -/
variable [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
    [Field K] [Fintype K] (w : Front F K)
variable {u : X → Raw F} {v : Y → Raw F}

section

/-- Orientation of the local joint sampler. -/
def face (i : Side) := StagePlay.face w.p (plan w.d i) (w.read i)

/-- The joint view exposes the label and the reply. -/
def Joint (a : Bank F X) (u : X → Raw F) :=
  View a (fun x => (u x).1.2) ∧ View a (fun x => (u x).2)

open Connes.Dinur.BridgeHybrid (mismatch)

omit [CharP F 2] [Algebra (ZMod 2) F] in
/-- Reduce a test to equality of two visible summaries of bounded width. -/
lemma check {A : Type} [AddCommGroup A] [Module F A] [Fintype A]
    {n : ℕ} {s : X → A} {t : Y → A} (h : Width F A n) (k : n ≤ 3600*65536)
    (l : View a s) (r : View b t) {q : X → Y → Bool}
    (e : ∀ x y, q x y = false ↔ s x = t y) : Match a b q := by
  obtain ⟨m,n,u,v,f⟩ := compare h k l r
  exact ⟨m,n,u,v,fun x y => (e x y).trans (by
    simpa only [decide_eq_false_iff_not,not_not] using f x y)⟩

/-- Compare the board character and receipt between the two first rows. -/
lemma eleven (h : FirstRow w true a u) (g : FirstRow w false b v) :
    Match a b (fun x y => Panel.test11 (face w false) (face w true) (u x) (v y)) := by
  refine check (Width.board.pair receipt) (by decide)
    (h.1.fst.pair h.2.2.2) (g.1.fst.pair g.2.2.2) ?_
  intro x y
  simp only [Panel.test11,Passage.disagree,mismatch,decide_eq_false_iff_not,not_not]
  rfl

/-- Compare the prompt and reply against the joint data. -/
lemma data (i : Side) (h : Joint a u) (g : FirstRow w i b v) :
    Match a b (fun x y => Panel.testD (face w i) (u x) (v y)) := by
  exact compare (query.pair reply) (by decide) (h.1.fst.pair h.2) (g.2.2.1.pair g.2.1)

/-- Compare the visible labels for the mirror test. -/
lemma reflect (i : Side) (h : Joint a u) (g : View b (fun y => (v y).1.2)) :
    Match a b (fun x y => Panel.testM (face w i) (u x) (v y)) := by
  refine check label le_rfl h.1 g ?_
  intro x y
  simp only [Panel.testM,mismatch,decide_eq_false_iff_not,not_not]
  rfl

end

/-! costcircuit.tex. Joint tag and both reference comparisons (sec:packing). -/
open Connes.Dinur.BridgeHybrid (mismatch)

variable (i : Side) (j : Fin 3)

/-- Read any requested head of the plan. -/
lemma heads {z : X → Query F} (h : View a z) :
    View a (fun x => (plan w.d i).head j (z x)) := by
  apply View.array
  intro k
  have t := h.atIndex k
  fin_cases j
  · exact View.const 0
  · exact t.fst.pair (View.const 0)
  · exact t.fst.pair (t.snd.fst.pair (View.const 0))

/-- Represent the joint tag check as a comparison. -/
lemma tag (h : Joint a u) (g : RefRow w i j b v) :
    Match a b (fun x y => Panel.testJ (face w i) j (u x) (v y)) := by
  refine check label le_rfl
    ((heads w i j h.1.fst).pair (h.1.snd.linear (w.p.pull ((plan w.d i).piece j))))
    (g.1.fst.pair g.2) ?_
  intro x y
  simp only [Panel.testJ,Travel.checkJ,mismatch,decide_eq_false_iff_not,not_not]
  rfl

/-- Represent the reference block check as a comparison. -/
lemma block (h : View a (fun x => (u x).1.1)) (g : RefRow w i j b v) :
    Match a b (fun x y => Panel.testX (face w i) j (u x) (v y)) := by
  refine check Width.board (by decide)
    (h.snd.linear (w.p.pull ((plan w.d i).piece j)))
    (g.1.snd.linear (w.p.pull ((plan w.d i).piece j))) ?_
  intro x y
  simp only [Panel.testX,Travel.checkX,mismatch,decide_eq_false_iff_not,not_not]
  rfl

end MIPStar.GapFormal.ScalePrice.Encoding
