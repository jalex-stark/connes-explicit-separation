import Connes.GapFormal.WiringObserve

/-! costpacked.tex. The whole rank and control computation on raw seed cells. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Wiring
open Finset Circuit First Feed
open First.Slot (Control Mode Side Prompt Geo Private Shared Pad)
open Wide (V Answer)
open First.Stage (Triple Packet Step Node)
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048

variable {F X I : Type} [Field F] {a b : Bank F X}

section
variable [Fintype F] [CharP F 2] (r : Root F)
variable [Algebra (ZMod 2) F] (e : Frame F) (c : Check) (i : Side)
    {v : X → Vault F} {y : X → Answer F}

include r in
/-- Compute the complete control information from the padded seed layout (sec:packed). -/
lemma active (q : Fintype.card F = 2^18) (h : (vault e).Has a v) :
    Can a (4711+488*4) (fun b => Active b (switches e) (fun x => seed (v x))) := by
  let s (x : X) := seed (v x)
  have w : View a s := seed_view ((vault_full e).get h)
  have p := (Input.unpacked h.fst.fst).pilot r
  have t := (Input.unpacked h.fst.snd).pilot r
  have l := (Input.unpacked h.snd.fst.fst.fst).flag r
  have k := (Input.unpacked h.snd.fst.fst.snd).flag r
  have j := ranks_seen r q w.snd.fst.snd.fst.fst w.snd.snd.snd.fst.fst
  refine (((p.pair t).pair (l.pair k)).pair j).seq (n:=596) ?_
  rintro b _ ⟨⟨⟨f,g⟩,m,n⟩,o⟩
  exact controls r (switches e) (s:=s) f g m n o

end

/-! costcircuit.tex. Seven candidate outputs or the zero record (sec:packing). -/
section

/-- Seven possible nontrivial comparison outputs. -/
inductive Branch where
  | point
  | payload (d : Bool)
  | last
  | first
  | triple
  | reply
  deriving Fintype, DecidableEq

/-- Count the seven candidate outputs. -/
lemma branches : Fintype.card Branch = 7 := by decide

/-- Choose a branch or no comparison from the two modes and type bits. -/
def route (i t o : Bool) : Kind → Kind → Option Branch
  | .line,.line => some .point
  | .line,.full => if t = Slot.facing (!i) o then some (.payload t) else none
  | .full,.line => if t = Slot.facing i o then some .last else none
  | .full,.full => some .first
  | .full,.prior => some .triple
  | .prior,.full => some .reply
  | _,_ => none

/-- Read a candidate triple with a zero default. -/
def lookup (f : Branch → Triple F) : Option Branch → Triple F
  | none => 0
  | some j => f j

/-- Express branch selection as a sum of masked values. -/
lemma look (f : Branch → Triple F) (w : Option Branch) :
    (∑ j, if w = some j then f j else 0) = lookup f w := by
  cases w <;> simp [lookup]

variable [Fintype F] [CharP F 2] (r : Root F)

include r in
/-- Select the three coordinates of a branch using 21 products. -/
lemma dispatch {t : X → Option Branch} {f : X → Branch → Triple F}
    (h : Lookup a t) (k : ∀ j, View a (fun x => f x j)) :
    Can a (21*4) (fun b => View b (fun x => lookup (f x) (t x))) := by
  let v (j : Branch) (x : X) : Triple F := if t x = some j then f x j else 0
  have c (j) : Can a (3*4) (fun b => View b (v j)) := by
    refine (choose r Width.receipt h (· = some j) (k j) (View.const 0)).map ?_
    exact fun _ _ p => p.congr fun x => by by_cases e : t x = some j <;> simp [v,e]
  have u := Can.each (R:=fun j b => View b (v j)) c
  rw [branches] at u
  exact u.map fun _ _ l => (View.sum (z:=v) l).congr fun x => look _ _

end

/-! The comparison chosen by each pair of modes (sec:packing). -/
variable [Fintype F] [CharP F 2] (r : Root F)

section
variable [Algebra (ZMod 2) F] (e : Frame F) (c : Check) (d : Control F) (i : Side)
    {s : X → Slot.Seed F} {y : X → Answer F}

section
open Wide (readAt)
open Slot (singleton)

/-- Candidate comparison triples from one slot reply. -/
def options (z : Geo F) (p : F) (m n : Mode) (y : Answer F) : Branch → Triple F
  | .point => singleton (readAt p y)
  | .payload t => singleton (payload r e c t z.1 z.2.1 z.2.2.1 (readAt p y))
  | .last => singleton (Arc.last (Slot.chain y))
  | .first => singleton (Arc.init (Slot.chain y))
  | .triple => Stage.triple (stage n) (Slot.chain y)
  | .reply => Stage.supply r.sym (z.2.2.1 (stage m)) z.2.2.2 (Slot.report y)

/-- The routing table gives the correct summary for each pilot pair. -/
lemma routes (t o : Bool) (z : Geo F) (p : F) (m n : Mode) (y : Answer F) :
    lookup (options r e c z p m n y) (route i t o (kind m) (kind n)) =
      Slot.summary r e c i t o z p m n y := by
  cases m <;> cases n <;> try rfl
  · by_cases h : t = Slot.facing (!i) o <;> simp [route,kind,Slot.summary,h,lookup,options]
  · by_cases h : t = Slot.facing i o <;> simp [route,kind,Slot.summary,h,lookup,options]

/-- Suppress all branches when the rank condition fails. -/
def selectBranch (z : Stamp) :=
  if live z then route i z.1.2.1 z.1.2.2 (own i z) (own (!i) z) else none

/-- Compute the list of candidates at the actual seed and reply. -/
def candidates (s : Slot.Seed F) (y : Answer F) :=
  options r e c s.1.2 (Slot.take i s).2.2.1 (mode d i s) (mode d (!i) s) y

/-- Evaluate the specified side of the physical comparison. -/
def actual (s : Slot.Seed F) (y : Answer F) :=
  let z := Slot.actual r e c d s
  if i then z.2 y else z.1 y

end

/-! Actual offer to the older game from each endpoint (sec:packed). -/
section

/-- The stamped index selects the actual offer from the candidates. -/
lemma selected (s : Slot.Seed F) (y : Answer F) :
    lookup (candidates r e c d i s y) (selectBranch i (stamp d s)) =
    actual r e c d i s y := by
  rw [selectBranch,owns,owns,actual,Slot.actual]
  by_cases h : Slot.keep d s
  · rw [if_pos ((live_iff d s).mpr h),if_pos h,candidates,routes]
    cases i <;> rfl
  rw [if_neg (mt (live_iff d s).mp h),if_neg h]
  cases i <;> rfl

/-- Route the selected offer using 21 controlled choices. -/
lemma output (l : Active a d s) (k : ∀ j, View a (fun x => candidates r e c d i (s x) (y x) j)) :
    Can a (21*4) (fun b => View b (fun x => actual r e c d i (s x) (y x))) := by
  have u := dispatch r (f:=fun x => candidates r e c d i (s x) (y x))
    (l.2.map (selectBranch i)) k
  exact u.map fun _ _ p => p.congr (fun x => selected r e c d i (s x) (y x))

omit [CharP F 2] [Fintype F] [Algebra (ZMod 2) F] in
/-- A visible point also gives its singleton representation. -/
lemma point {f : X → F} (h : Seen a f) : View a (fun x => Slot.singleton (f x)) :=
  (h.view.pair (View.const _)).pair (View.const _)

end

/-! Combine all local candidate computations before routing. -/
open Wide (readAt)

variable {p : X → F} {m n : X → Mode} {z : X → Geo F}

/-- Compute every candidate for the old comparison before selecting one (sec:packing). -/
lemma compute (k : Lookup a m) (l : Lookup a n) (h : (shared e).Has a z)
    (g : Seen a p) (u : View a y) :
    Can a (153 + 9809*4) (fun b => ∀ j, View b (fun x =>
      options r e c (z x) (p x) (m x) (n x) (y x) j)) := by
  have w := (shared_full e).get h
  have grid (i) : Stored a (fun x => (z x).2.2.1 i) := Input.stored h.snd.snd.fst i
  let line (x : X) := readAt (p x) (y x)
  have rel : Can a (459*4) (fun b => Seen b line) := horner r g u
  have z₁ := (full r u l).pair (supply_seen r u w.snd.snd.snd k w.snd.snd.fst)
  rw [show 153+9809*4 = 459*4+(459*4+290*4)+(153+8601*4) by decide]
  refine (rel.pair z₁).seq (n:=153+8601*4) ?_
  rintro b hb ⟨t,f,j⟩
  have v := packed_values r e c (p:=fun x => (z x).1)
    (z:=fun x => (z x).2.2.1) (fun i => (grid i).mono hb) (h.fst.mono hb)
    (w.snd.fst.mono hb) t
  refine v.map ?_
  intro b' l' out branch
  have raw := chain (u.mono (hb.trans l'))
  cases branch with
  | point => exact point (t.mono l')
  | payload i => exact point (out i)
  | last => exact point (raw.fst.atIndex (Fin.last 153)).seen
  | first => exact point (raw.fst.atIndex 0).seen
  | triple => exact f.mono l'
  | reply => exact j.mono l'

end

/-! The exact old comparison attached to the seed (sec:packing). -/
variable [Algebra (ZMod 2) F] (e : Frame F) (c : Check) (i : Side)
    {v : X → Vault F} {y : X → Answer F}

/-- Compute the offer attached to the seed in the vault. -/
lemma offer (t : (vault e).Has a v) (g : View a y)
    (h : Active a (switches e) (fun x => seed (v x))) :
    Can a (153+9809*4+21*4)
      (fun b => View b (fun x => actual r e c (switches e) i (seed (v x)) (y x))) := by
  have w := seed_view ((vault_full e).get t)
  have p := (private_view i w).snd.snd.fst.seen
  have h₁ : (shared e).Has a (fun x => (seed (v x)).1.2) := t.snd.snd.fst
  have k := compute r e c (h.1 i) (h.1 (!i)) h₁ p g
  exact k.seq fun _ l j => output r e c (switches e) i (h.mono _ l) j

/-- Recover the seed from the vault component of the input. -/
def unpack (x : Vault F × Answer F) := seed x.1

/-- The circuit exposes the actual offer on the vault and answer. -/
def Observations (a : Bank F (Vault F × Answer F)) :=
  View a (fun x => Slot.ask (switches e) i (unpack x)) ∧
    View a (fun x => actual r e c (switches e) i (unpack x) x.2)

/-- Build all observations from the fields of the data input. -/
lemma build (q : Fintype.card F = 2^18) :
    Can (data e).bank ((4711+488*4) + (1029*4 + (153+9809*4+21*4)))
      (fun b => Observations r e c i b) := by
  have h := (data e).has.fst
  refine (active r e q h).seq ?_
  intro b l k
  have t := seed_view ((vault_full e).get (h.mono l))
  exact (sampler r (switches e) i t k).pair
    (offer r e c i (h.mono l) ((Input.full_free (Fin 460)).get ((data e).has.snd.mono l)) k)

/-! Complete per-slot legal data layout, before the extra spin (sec:packed). -/

/-- Local vault and answer supplied to the data circuit. -/
abbrev Data (F : Type) := Vault F × Answer F

/-- Computed fields, bits, controls and the two local observations. The proof retains 1,053 cells
of slack within the 60,347-cell allowance. -/
theorem available (q : Fintype.card F = 2^18) :
    ∃ l : Input F (Data F) 59294, l.Full ∧ Observations r e c i l.bank := by
  obtain ⟨b,h,k,t,w⟩ := (build r e c i q).run (data e).legal
  have p : b.count ≤ 59294 :=
    k.trans ((Nat.add_le_add_right (data e).count _).trans (by decide))
  have f : View (data e).bank id := data_full e
  exact ⟨⟨b,h,p⟩,f.mono t,w⟩

/-- Realize a full input exposing the observations within 60,347 cells. -/
theorem data_input (q : Fintype.card F = 2^18) :
    ∃ l : Input F (Data F) 60347, l.Full ∧ Observations r e c i l.bank := by
  obtain ⟨l,h,k⟩ := available r e c i q
  exact ⟨⟨l.bank,l.legal,l.count.trans (by decide)⟩,h,k⟩

end MIPStar.GapFormal.ScalePrice.Wiring
