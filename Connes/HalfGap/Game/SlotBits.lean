import Connes.HalfGap.Base
import Connes.HalfGap.Game.CastSides
import Connes.HalfGap.Game.ChipPattern
import Connes.HalfGap.Game.ChipProducts
import Connes.HalfGap.Game.ChipRow
import Connes.HalfGap.Game.Condition
import Connes.HalfGap.Game.FolioJoint
import Connes.HalfGap.Game.FormValue
import Connes.HalfGap.Game.Interpolate
import Connes.HalfGap.Game.Local
import Connes.HalfGap.Game.MinorFlags
import Connes.HalfGap.Game.Size
import Connes.HalfGap.Game.Splice

/-! Two index bits, a nine-bit ticket and a six-bit color. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Cable
open Finset Chip ScalePrice
open ScalePrice.First
open ScalePrice.First.Slot (Mode Side Geo)
open ScalePrice.Wide (V Answer)
open ScalePrice.First.Stage (Triple Packet Step Node)
open ScalePrice.Feed (Width Bits)
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F X I : Type} [Field F] {a b : Bank F X}
open MIPStar.GapFormal.HalfGap.Feed (Vault Ticket Pilot Colors)
open ScalePrice.Feed (code1 switches parts partitionBits)
variable [Fintype F] [CharP F 2] (r : Root F)
variable [Algebra (ZMod 2) F] (e : Frame F) {v : X → Vault F}

def ticketCode : Bits 9 ≃ Ticket :=
  Fintype.equivOfCardEq (by simp [Bits,ZMod.card,Ticket,Step])

def colorCode : Bits 6 ≃ (Fin 25 ⊕ Fin 39) :=
  Fintype.equivOfCardEq (by simp [Bits,ZMod.card])

def booth : Feed.Control F where
  old := switches e
  pilot := (parts e 1 17 rfl).trans (Equiv.prodCongr code1 ((halves _ 1 16).trans
    (Equiv.prodCongr code1 ((halves _ 9 7).trans (Equiv.prodCongr ticketCode
      (Fintype.equivOfCardEq (by simp [ZMod.card])))))))
  colors := (parts e 6 12 rfl).trans (Equiv.prodCongr colorCode
    (Fintype.equivOfCardEq (by simp [Bits,ZMod.card])))
variable {f : X → F}

def Keys (a : Bank F X) (e : Frame F) (f : X → F) :=
  Lookup a (fun x => Feed.index (booth e) (f x)) ∧
    Lookup a (fun x => Feed.indexB (booth e) (f x)) ∧
    Lookup a (fun x => Feed.label (booth e) (f x))

include r in
lemma keys (h : Unpacked e a f) : Can a 510 (fun b => Keys b e f) := by
  let q := partitionBits 1 17 rfl
  let t : Fin 1 ⊕ Fin 16 ≃ Fin 17 := finSumFinEquiv
  let k : Fin 9 ⊕ Fin 7 ≃ Fin 16 := finSumFinEquiv
  have i := h.table r (n:=0) (fun j => q (.inl j))
  have u := h.table r (n:=0) (fun j => q (.inr (t (.inl j))))
  have z := h.table r (n:=8) (fun j => q (.inr (t (.inr (k (.inl j))))))
  exact (i.pair (u.pair z)).map fun _ _ w =>
    ⟨w.1.map code1,w.2.1.map code1,w.2.2.map ticketCode⟩

include r in
lemma colors (h : Unpacked e a f) :
    Can a 62 (fun b => Lookup b (fun x => Feed.isLine (booth e) (f x))) :=
  (h.table r (n:=5) (fun j => partitionBits 6 12 rfl (.inl j))).map
    fun _ _ w => w.map (fun k => (colorCode k).isLeft)
end MIPStar.GapFormal.HalfGap.Cable
end

/-! Conditional lookups and the pass, line, full and prefix modes. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Cable
open Finset Chip ScalePrice
open ScalePrice.First
open ScalePrice.First.Slot (Mode Side Geo)
open ScalePrice.Wide (V Answer)
open ScalePrice.First.Stage (Triple Packet Step Node)
open ScalePrice.Feed (Width Bits)
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F X I : Type} [Field F] {a b : Bank F X}
open MIPStar.GapFormal.HalfGap.Feed (Vault Ticket Pilot Colors)
open ScalePrice.Feed (code1 switches parts partitionBits)
variable [Fintype F] [CharP F 2] (r : Root F)
variable [Algebra (ZMod 2) F] (e : Frame F) {v : X → Vault F}

include r in
omit [Algebra (ZMod 2) F] in
lemma mux {J : Type} {j : X → J} {u w : X → I} [Fintype I]
    (l : Lookup a j) (p : J → Prop) (h : Lookup a u) (k : Lookup a w) :
    Can a (Fintype.card I) (fun b => Lookup b (fun x => if p (j x) then u x else w x)) := by
  let f i x := if i = (if p (j x) then u x else w x) then (1:F) else 0
  have one (i : I) : Can a 1 (fun b => Seen b (f i)) := by
    let g (z : I) := if i = z then (1:F) else 0
    exact (scalar r l p (h g) (k g)).map fun _ _ t => t.congr fun x => by
      by_cases e : p (j x) <;> simp [f,g,e]
  have s := Can.each (R:=fun i b => Seen b (f i)) one
  rw [mul_one] at s
  exact s.map fun _ _ q => Lookup.indicators q

omit [Fintype F] [CharP F 2] in
lemma Keys.mono {f : X → F} (k : Keys a e f) (h : a ≤ b) : Keys b e f :=
  ⟨k.1.mono h,k.2.1.mono h,k.2.2.mono h⟩

abbrev Markers := Bool × Bool × Bool

def groupTag (s : Markers) := if s.1 then
  (if s.2.1 then Feed.Tag.line else .rare) else .pass

def core (i : Side) (s : Markers) : Mode :=
  match groupTag s with
  | .line => .line
  | .rare => if s.2.2 = i then .full else .skip
  | .pass => .skip

def prior (i : Side) (s : Markers) := groupTag s = .rare ∧ s.2.2 ≠ i

lemma count_modes : Fintype.card Mode = 156 := by decide

include r in
omit [Algebra (ZMod 2) F] in
lemma read_mode (i : Side) {s : X → Markers} {w : X → Ticket} (h : Lookup a s)
    (k : Lookup a w) : Can a 156 (fun b => Lookup b (fun x =>
      if prior i (s x) then Mode.prior (Feed.stage (w x)) else core i (s x))) := by
  have t := mux r h (prior i) (k.map (Mode.prior ∘ Feed.stage)) (h.map (core i))
  rw [count_modes] at t
  exact t
end MIPStar.GapFormal.HalfGap.Cable
end

/-! The marker bits give the stage and determine which coordinates are visible. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Cable
open Finset Chip ScalePrice
open ScalePrice.First
open ScalePrice.First.Slot (Mode Side Geo)
open ScalePrice.Wide (V Answer)
open ScalePrice.First.Stage (Triple Packet Step Node)
open ScalePrice.Feed (Width Bits)
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F X I : Type} [Field F] {a b : Bank F X}
open MIPStar.GapFormal.HalfGap.Feed (Vault Ticket Pilot Colors)
open ScalePrice.Feed (code1 switches parts partitionBits)
variable [Fintype F] [CharP F 2] (r : Root F)
variable [Algebra (ZMod 2) F] (e : Frame F) {v : X → Vault F}

def grab (b : Bool) (u : F × F) := if b then u.2 else u.1
variable (d : Feed.Control F) (i : Side)

def ink (x : Vault F) := grab (Feed.index d (Feed.priv i x)) x.1.2

def extra (x : Vault F) := grab (Feed.indexB d (Feed.priv i x)) x.2.1.2.2

def marks (x : Vault F) : Markers :=
  (Feed.live (Feed.label d (Feed.priv i x)),
    Feed.isLine d (ink d i x),Slot.bit d.old (extra d i x))

omit [Algebra (ZMod 2) F] [Fintype F] [CharP F 2] in
lemma visible_eq (x : Vault F) : (Feed.visible d i x).2 =
    if (marks d i x).1 then ink d i x else 0 := Feed.selected ..

omit [Algebra (ZMod 2) F] [Fintype F] [CharP F 2] in
lemma marked (x : Vault F) : Feed.tag d (Feed.visible d i x) = groupTag (marks d i x) := by
  simp only [groupTag,Feed.tag,visible_eq]
  change (if (marks d i x).1 then (if _ then _ else _) else _) = _
  cases h : (marks d i x).1 <;> simp only [Bool.false_eq_true,if_true,if_false]
  rfl

omit [Algebra (ZMod 2) F] [Fintype F] [CharP F 2] in
lemma extra_eq (x : Vault F) : (Feed.screen d i x).2.2 =
    if groupTag (marks d i x) = .rare then extra d i x else 0 := by
  rw [Feed.screen,Feed.info_get]
  simp only [Feed.orient,marked]
  by_cases q : groupTag (marks d i x) = .rare
  · simp only [if_pos q]
    unfold extra grab
    change (Feed.first (Feed.indexB d (Feed.priv i x))).get _ = _
    cases Feed.indexB d (Feed.priv i x) <;> rfl
  simp only [if_neg q]
  rfl

omit [Algebra (ZMod 2) F] [Fintype F] [CharP F 2] in
lemma format_eq (x : Vault F) :
    (if prior i (marks d i x) then Mode.prior (Feed.stage (Feed.label d (Feed.priv i x)))
     else core i (marks d i x)) = Feed.format d i x := by
  rw [Feed.format,Feed.mode,marked,extra_eq,core,prior]
  cases groupTag (marks d i x) <;> simp
  simp [marks,Feed.visible]
  split_ifs <;> simp_all
end MIPStar.GapFormal.HalfGap.Cable
end

/-! From raw record bits to each side's mode, with a repeated color table allowance. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Cable
open Finset Chip ScalePrice
open ScalePrice.First
open ScalePrice.First.Slot (Mode Side Geo)
open ScalePrice.Wide (V Answer)
open ScalePrice.First.Stage (Triple Packet Step Node)
open ScalePrice.Feed (Width Bits)
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F X I : Type} [Field F] {a b : Bank F X}
open MIPStar.GapFormal.HalfGap.Feed (Vault Ticket Pilot Colors)
open ScalePrice.Feed (code1 switches parts partitionBits)
variable [Fintype F] [CharP F 2] (r : Root F)
variable [Algebra (ZMod 2) F] (e : Frame F) {v : X → Vault F}
variable (i : Side)

abbrev Info (e : Frame F) (i : Side) (v : X → Vault F) (a : Bank F X) :=
  Keys a e (fun x => Feed.priv i (v x)) ∧ Lookup a (fun x => marks (booth e) i (v x)) ∧
    Lookup a (fun x => Feed.format (booth e) i (v x))

omit [Fintype F] [CharP F 2] in
lemma Info.mono (h : Info e i v a) (t : a ≤ b) : Info e i v b :=
  ⟨Keys.mono e h.1 t,h.2.1.mono t,h.2.2.mono t⟩

include r in
lemma make_markers (k : Keys a e (fun x => Feed.priv i (v x)))
    (h : Lookup a (fun x => Feed.isLine (booth e) (v x).1.2.1))
    (j : Lookup a (fun x => Feed.isLine (booth e) (v x).1.2.2))
    (l : Lookup a (fun x => Slot.bit (switches e) (v x).2.1.2.2.1))
    (m : Lookup a (fun x => Slot.bit (switches e) (v x).2.1.2.2.2)) :
    Can a 16 (fun b => Lookup b (fun x => marks (booth e) i (v x))) := by
  have y := mux r k.1 (· = true) j h
  have z := mux r k.2.1 (· = true) m l
  rw [Fintype.card_bool] at y z
  refine (y.pair z).seq (n:=12) ?_
  rintro b hb ⟨u,w⟩
  have t := u.pair r w
  rw [Fintype.card_bool] at t
  refine t.seq (n:=8) ?_
  intro c hc f
  have s := ((k.2.2.map Feed.live).mono (hb.trans hc)).pair r f
  rw [Fintype.card_prod,Fintype.card_bool] at s
  refine s.map fun _ _ g => g.congr ?_
  intro x
  simp only [marks,ink,extra,grab]
  split_ifs <;> rfl

include r in
lemma verify_mode (h : (vault e).Has a v) :
    Can a 806 (fun b => Info e i v b) := by
  have u : (Input.bits e).Has a (fun x => Feed.priv i (v x)) := by
    cases i
    · exact h.fst.fst.fst
    · exact h.fst.fst.snd
  have p := keys r e (Input.unpacked u)
  have s := colors r e (Input.unpacked h.fst.snd.fst)
  have t := colors r e (Input.unpacked h.fst.snd.snd)
  have y := (Input.unpacked h.snd.fst.snd.snd.fst).flag r
  have z := (Input.unpacked h.snd.fst.snd.snd.snd).flag r
  refine (p.pair ((s.pair t).pair (y.pair z))).seq (n:=172) ?_
  rintro b _ ⟨k,⟨l,j⟩,f,g⟩
  refine (make_markers r e i k l j f g).seq (n:=156) ?_
  intro c hc r'
  exact (read_mode r i r' (k.2.2.mono hc)).map fun _ hd w =>
    ⟨Keys.mono e k (hc.trans hd),r'.mono hd,w.congr fun x => format_eq _ i (v x)⟩

end MIPStar.GapFormal.HalfGap.Cable
end

/-! The seed view and active choices from the two pilot modes and three rank flags. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Cable
open Finset Chip ScalePrice
open ScalePrice.First
open ScalePrice.First.Slot (Mode Side Geo)
open ScalePrice.Wide (V Answer)
open ScalePrice.First.Stage (Triple Packet Step Node)
open ScalePrice.Feed (Width Bits)
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F X I : Type} [Field F] {a b : Bank F X}
open MIPStar.GapFormal.HalfGap.Feed (Vault Ticket Pilot Colors)
open ScalePrice.Feed (code1 switches parts partitionBits)
variable [Fintype F] [CharP F 2] (r : Root F)
variable [Algebra (ZMod 2) F] (e : Frame F) {v : X → Vault F}
variable (i : Side)
local notation "D" => booth e
local notation "S" => (Feed.seed D ∘ v)

omit [Fintype F] [CharP F 2] in
lemma info_mode (t : Info e i v a) :
    Lookup a (fun x => mode (switches e) i (S x)) := by
  refine t.2.2.congr ?_
  intro x
  unfold mode
  simp only [Function.comp_apply,Feed.pick_seed]
  exact (Feed.playing D i (v x)).symm

omit [Fintype F] [CharP F 2] in
lemma local_view (h : View a v) (k : Info e i v a) :
    View a (fun x => Feed.localSeed D i (v x)) := by
  have y : Seen a (fun x => Feed.pilotWord D (Feed.format D i (v x))) :=
    k.2.2 (Feed.pilotWord D)
  have z : View a (fun x => Feed.dir i (v x)) := by
    cases i
    · exact h.snd.fst.fst.fst
    · exact h.snd.fst.fst.snd
  have w : View a (fun x => Feed.param i (v x)) := by
    cases i
    · exact h.snd.snd.snd.fst
    · exact h.snd.snd.snd.snd
  exact y.view.pair ((z.pair (View.const 0)).pair (w.pair ((View.const 0).pair (View.const 0))))

omit [Fintype F] [CharP F 2] in
lemma seed_view (h : View a v) (k : ∀ j, Info e j v a) : View a S :=
  (h.snd.fst.snd.fst.pair h.snd.snd.fst).pair ((local_view e false h (k false)).pair
    (local_view e true h (k true)))

def Prepared (e : Frame F) (v : X → Vault F) (a : Bank F X) :=
  (∀ j, Info e j v a) ∧ Active a (switches e) (Feed.seed (booth e) ∘ v)

include r in
lemma prepare (q : Fintype.card F = 2^18) (h : (vault e).Has a v) :
    Can a 2719 (Prepared e v) := by
  have w := (vault_full e).get h
  have p := verify_mode r e false h
  have t := verify_mode r e true h
  have l := (Input.unpacked h.snd.fst.snd.fst.fst).flag r
  have k := (Input.unpacked h.snd.fst.snd.fst.snd).flag r
  have j := ranks_seen r q w.snd.fst.fst.fst w.snd.fst.fst.snd
  refine (((p.pair t).pair (l.pair k)).pair j).seq (n:=596) ?_
  rintro b _ ⟨⟨⟨f,g⟩,m,n⟩,o⟩
  refine (controls r (switches e) (s:=S) (info_mode e false f)
    (info_mode e true g) m n o).map ?_
  intro c l u
  refine ⟨?_,u⟩
  rintro (_|_)
  · exact Info.mono e false f l
  · exact Info.mono e true g l
end MIPStar.GapFormal.HalfGap.Cable
end

/-! The four extra gated coordinates recover the complete HalfGap prompt. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Cable
open Finset Chip ScalePrice
open ScalePrice.First
open ScalePrice.First.Slot (Mode Side Geo)
open ScalePrice.Wide (V Answer)
open ScalePrice.First.Stage (Triple Packet Step Node)
open ScalePrice.Feed (Width Bits)
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F X I : Type} [Field F] {a b : Bank F X}
open MIPStar.GapFormal.HalfGap.Feed (Vault Ticket Pilot Colors)
open ScalePrice.Feed (code1 switches parts partitionBits)
variable [Fintype F] [CharP F 2] (r : Root F)
variable [Algebra (ZMod 2) F] (e : Frame F) {v : X → Vault F}
variable (i : Side)
local notation "D" => booth e
local notation "S" => (Feed.seed D ∘ v)

include r in
lemma ink_seen (h : View a v) (k : Info e i v a) :
    Can a 2 (fun b => Seen b (fun x => (Feed.visible D i (v x)).2)) := by
  have u := scalar r k.1.1 (· = true) h.fst.snd.snd.seen h.fst.snd.fst.seen
  refine u.seq (n:=1) ?_
  intro b l u
  exact (scalar r (k.2.1.mono l) (fun z => z.1 = true) u (Seen.const 0)).map fun _ _ t =>
    t.congr fun x => by rw [visible_eq,ink,grab]; split_ifs <;> rfl

include r in
lemma extra_seen (h : View a v) (k : Info e i v a) :
    Can a 2 (fun b => Seen b (fun x => (Feed.screen D i (v x)).2.2)) := by
  have w := h.snd.fst.snd.snd
  have u := scalar r k.1.2.1 (· = true) w.snd.seen w.fst.seen
  refine u.seq (n:=1) ?_
  intro b l u
  exact (scalar r (k.2.1.mono l) (fun z => groupTag z = .rare) u (Seen.const 0)).map
    fun _ _ t => t.congr fun x => by rw [extra_eq,extra,grab]; split_ifs <;> rfl

omit [Fintype F] [CharP F 2] [Algebra (ZMod 2) F] in
lemma private_view {s : X → Slot.Seed F} (h : View a s) :
    View a (fun x => Slot.take i (s x)) := by
  cases i
  · exact h.snd.fst
  · exact h.snd.snd

include r in
lemma visible_prompt (h : View a v) (k : Prepared e v a) :
    Can a 1033 (fun b => View b (fun x => Feed.ask D i (v x))) := by
  have y := seed_view e h k.1
  have t := visit r (switches e) (k.2.1 i) (k.2.line _ i) y.fst (private_view i y)
  have w := (ink_seen r e i h (k.1 i)).pair (extra_seen r e i h (k.1 i))
  refine (t.pair w).map ?_
  rintro b l ⟨p,u,j⟩
  have z : View b (fun x => Feed.forget D i (Feed.ask D i (v x))) :=
    p.congr fun x => (Feed.prompt_eq D i (v x)).symm
  have g : View a (fun x => Feed.priv i (v x)) := by
    cases i
    · exact h.fst.fst.fst
    · exact h.fst.fst.snd
  exact ((g.mono l).pair u.view).pair ((z.snd.fst.fst.pair
    (z.snd.fst.snd.pair j.view)).pair z.snd.snd.fst)
end MIPStar.GapFormal.HalfGap.Cable
end

/-! Combine the two readings in 6,982 pairs after both decks of 918 towers. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Cable
open Finset Chip ScalePrice
open ScalePrice.First
open ScalePrice.First.Slot (Mode Side Geo)
open ScalePrice.Wide (V Answer)
open ScalePrice.First.Stage (Triple Packet Step Node)
open ScalePrice.Feed (Width Bits)
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F X I : Type} [Field F] {a b : Bank F X}
open MIPStar.GapFormal.HalfGap.Feed (Vault Ticket Pilot Colors)
open ScalePrice.Feed (code1 switches parts partitionBits)
variable [Fintype F] [CharP F 2] (r : Root F)
variable [Algebra (ZMod 2) F] (e : Frame F) {v : X → Vault F}
variable (i : Side)
local notation "D" => booth e
local notation "S" => (Feed.seed D ∘ v)

def Rack (a : Bank F X) (r : Root F) (e : Frame F) (v : X → Vault F) :=
  Ready a r e (fun x => (v x).2.2.1.1) (fun x => (v x).2.2.1.2.2.1)

omit [Fintype F] in
lemma Rack.mono (k : Rack a r e v) (p : a ≤ b) : Rack b r e v :=
  ⟨k.1.trans p,k.2.trans p⟩
variable (c : Check) {y : X → Answer F}

lemma offer (t : (vault e).Has a v) (g : View a y)
    (h : Prepared e v a) (m : Rack a r e v) :
    Can a 3230 (fun b => View b (fun x => actual r e c (switches e) i (S x) (y x))) := by
  have w := seed_view e ((vault_full e).get t) h.1
  have p := (private_view i w).snd.snd.fst.seen
  have z : (geo e).Has a (fun x => (S x).1.2) := t.snd.snd.fst
  have k := compute r e c (h.2.1 i) (h.2.1 (!i)) z m p g
  exact k.seq (n:=21) fun _ l j => output r e c (switches e) i (h.2.mono _ l) j

def Observations (a : Bank F (Data F)) :=
  View a (fun x => Feed.ask D i x.1) ∧
  View a (fun x => actual r e c (switches e) i (Feed.seed D x.1) x.2)

lemma build {a : Bank F (Data F)} (q : Fintype.card F = 2^18)
    (h : (data e).bank ≤ a) (m : Rack a r e Prod.fst) :
    Can a 6982 (Observations r e i c) := by
  have p := (data e).has.fst.mono h
  refine (prepare r e q p).seq (n:=4263) ?_
  intro b l k
  have t := (vault_full e).get (p.mono l)
  exact (visible_prompt r e i t k).pair
    (offer r e i c (p.mono l) ((data_full e).snd.mono (h.trans l)) k (m.mono r e l))

def stack : Bank F (Data F) :=
  (towers r e (fun x => x.1.2.2.1.1.1) (fun x => x.1.2.2.1.2.2.1)).join
    (towers r e (fun x => x.1.2.2.1.1.2) (fun x => x.1.2.2.1.2.2.1))

omit [Fintype F] in
lemma stack_size : (stack r e).count = 1836 := by
  rw [stack,Bank.count_join,size,size]

lemma stack_pinned : Pins (data e).bank (stack r e) := by
  have h := (data e).has.fst.snd.snd.fst
  have v := fun i => Input.stored h.snd.snd.fst i
  exact (build_towers r e v h.fst.fst).parallel (build_towers r e v h.fst.snd)

end MIPStar.GapFormal.HalfGap.Cable
end

/-! Certified first-role layout with explicit cell and pair counts. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Cable
open Finset Chip ScalePrice
open ScalePrice.First
open ScalePrice.First.Slot (Mode Side Geo)
open ScalePrice.Wide (V Answer)
open ScalePrice.First.Stage (Triple Packet Step Node)
open ScalePrice.Feed (Width Bits)
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F X I : Type} [Field F] {a b : Bank F X}
open MIPStar.GapFormal.HalfGap.Feed (Vault Ticket Pilot Colors)
open ScalePrice.Feed (code1 switches parts partitionBits)
variable [Fintype F] [CharP F 2] (r : Root F)
variable [Algebra (ZMod 2) F] (e : Frame F) {v : X → Vault F}
variable (i : Side)
variable (c : Check)

/-- For one slot the data bank uses 23,553 cells before the opposite spin. -/
theorem available (q : Fintype.card F = 2^18) :
    ∃ l : Parcel F (Data F) 23553 10654 1836,
      View l.bank id ∧ Observations r e i c l.bank := by
  let B := (data e).bank.join (stack r e)
  have h : Legal B := (data e).legal.extend (stack_pinned r e)
  have u : Room B (2245+1836*4) (0+1836*2) (0+1836) :=
    (data e).parcel.room.join (Room.four (stack_size r e).le)
  have v : Rack B r e Prod.fst :=
    ⟨(Bank.left ..).trans (Bank.right ..),(Bank.right ..).trans (Bank.right ..)⟩
  obtain ⟨l,k,j⟩ := (build r e i c q (Bank.left ..) v).place h u
  have g : View (data e).bank id := data_full e
  exact ⟨l,g.mono ((Bank.left ..).trans k),j⟩

end MIPStar.GapFormal.HalfGap.Cable
end
