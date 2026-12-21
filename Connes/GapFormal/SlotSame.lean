import Connes.GapFormal.ArcIdeal

/-! costfirst.tex. A pilot is a whole field entry. Prefix aliases occur three times each (sec:intermediate). -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First.Slot
open Signal (Draw)
open Arc Stage Finset
open Wide (V Answer Lines through readAt Outcome)
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {F A B Z : Type} [Field F] [Fintype F]
local notation "U" => Draw.uniform

section

/-- Pilot choices for a line, a full transcript, a prefix stage or a skipped test. -/
inductive Mode
  | line
  | full
  | prior (j : Step)
  | skip
  deriving DecidableEq, Fintype

/-- The line choice witnesses nonemptiness of the pilot type. -/
instance : Nonempty Mode := ⟨.line⟩
/-- Pilot codes with three copies of each prefix stage. -/
abbrev Codes := Fin 730 ⊕ Fin 425 ⊕ (Fin 3 × Step) ⊕ Fin 434
/-- Additional bits of the field entry after selecting a pilot code. -/
abbrev Extra := Fin 128
/-- Remaining bits of a flag entry after selecting its Boolean value. -/
abbrev High := Fin (2^17)
/-- Choices within each pilot class and the unused pilot bits. -/
abbrev Alias := Fin 730 × Fin 425 × Fin 3 × Fin 434 × Extra

/-- Bijections splitting field values into pilot and flag data. -/
structure Control (F : Type) where
  pilot : F ≃ Codes × Extra
  flag : F ≃ Bool × High

/-- Interpret a pilot code as a test mode. -/
def kind : Codes → Mode
  | .inl _ => .line
  | .inr (.inl _) => .full
  | .inr (.inr (.inl (_,j))) => .prior j
  | .inr (.inr (.inr _)) => .skip

/-- Select a code of the requested mode using the supplied choices. -/
def ticket (a : Alias) : Mode → Codes
  | .line => .inl a.1
  | .full => .inr (.inl a.2.1)
  | .prior j => .inr (.inr (.inl (a.2.2.1,j)))
  | .skip => .inr (.inr (.inr a.2.2.2.1))

variable (d : Control F)

/-- Read the mode of a pilot field element. -/
def play (x : F) := kind (d.pilot x).1
/-- Encode a chosen mode as a field element using the extra choices. -/
def castMode (a : Alias) (m : Mode) := d.pilot.symm (ticket a m,a.2.2.2.2)
/-- Read the Boolean part of a flag entry. -/
def bit (x : F) := (d.flag x).1
/-- Encode a flag bit together with the remaining bits. -/
def castBit (i : High) (b : Bool) := d.flag.symm (b,i)

omit [Field F] [Fintype F]

/-- The pilot recovers the encoded mode. -/
lemma play_cast (a : Alias) (m : Mode) : play d (castMode d a m) = m := by
  simp only [play,castMode,Equiv.apply_symm_apply]
  cases m <;> rfl

/-- The flag recovers the encoded bit. -/
lemma bit_cast (a : High) (b : Bool) : bit d (castBit d a b) = b := by
  simp [bit,castBit]

/-- There are exactly 2048 pilot codes. -/
lemma count : Fintype.card Codes = 2048 := by
  simp only [Codes,Step,Fintype.card_sum,Fintype.card_fin,Fintype.card_prod]

end

/-! Conditional aliases and exact probabilities of all four pilot intervals (sec:intermediate). -/
section

/-- Distribution of modes induced by a uniform pilot code. -/
def lot := (U Codes).map kind

/-- Split the uniform code average into four classes. -/
lemma split_code (f : Codes → ℝ) :
    (U Codes).E f =
      lineRate*(U (Fin 730)).E (fun i => f (.inl i))+
      fullRate*(U (Fin 425)).E (fun i => f (.inr (.inl i)))+
      prefixRate*(U (Fin 3)).E (fun i =>
        (U Step).E fun j => f (.inr (.inr (.inl (i,j)))))+
      passRate*(U (Fin 434)).E (fun i => f (.inr (.inr (.inr i)))) := by
  simp only [Draw.E,Draw.uniform,count,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Step,Fintype.card_fin,Nat.cast_ofNat,← mul_sum,lineRate,fullRate,prefixRate,passRate]
  ring

/-- Compute the four exact mode probabilities including the uniform stage. -/
theorem lot_E (f : Mode → ℝ) :
    lot.E f =
      lineRate*f .line+fullRate*f .full+prefixRate*(U Step).E (fun j => f (.prior j))+
      passRate*f .skip := by
  rw [lot,Draw.map_E,split_code]
  simp only [kind,Draw.const]

/-- Produce a uniform code by sampling a mode and its internal choices. -/
lemma tickets (f : Codes → ℝ) :
    (U Codes).E f = (U (Fin 730 × Fin 425 × Fin 3 × Fin 434)).E (fun a =>
      lot.E fun m => f (ticket (a.1,a.2.1,a.2.2.1,a.2.2.2,0) m)) := by
  rw [split_code]
  simp only [Wire.uniform_prod,lot_E,Draw.add,Draw.scale,ticket,Draw.const]

variable (d : Control F)
/-- Produce a uniform pilot entry with the prescribed mode distribution. -/
theorem pilots (f : F → ℝ) :
    (U F).E f = (U Alias).E (fun a => lot.E fun m => f (castMode d a m)) := by
  rw [← Wire.uniform_equiv d.pilot.symm f,Wire.uniform_prod,Draw.flip]
  simp only [tickets,Wire.uniform_prod]
  simp only [castMode]
  rw [Draw.flip]
  refine Draw.cong _ fun i => ?_
  rw [Draw.flip]
  refine Draw.cong _ fun j => ?_
  rw [Draw.flip]
  refine Draw.cong _ fun k => ?_
  rw [Draw.flip]
  refine Draw.cong _ fun a => Draw.cong _ fun h => ?_
  rfl

/-- Separate a uniform flag entry into a fair bit and the other bits. -/
theorem flags (f : F → ℝ) :
    (U F).E f = (U High).E fun a => (U Bool).E fun b => f (castBit d a b) := by
  rw [← Wire.uniform_equiv d.flag.symm f,Wire.uniform_prod,Draw.flip]
  rfl

end

/-! The local view including every private filler and both type words (sec:intermediate). -/
section

/-- Pair of old addresses, weights and transcript packet. -/
abbrev Geo (F : Type) := First.Pair F × First.Weight F × Packet F
/-- Unused field coordinates padding the local prompt. -/
abbrev Pad (F : Type) := Fin 24 → F
/-- Common flag entries and data of the two questions. -/
abbrev Shared (F : Type) := (F × F) × Geo F
/-- Local random fields for selecting a mode, line and filler. -/
abbrev Private (F : Type) := F × (V F × F) × F × Geo F × Pad F
/-- Visible question after selecting the local fields. -/
abbrev Prompt (F : Type) := F × (V F × F) × Geo F × Pad F
/-- All common and private randomness for one slot. -/
abbrev Seed (F : Type) := Shared F × Private F × Private F
/-- Index of the receiving player. -/
abbrev Side := Bool

/-- Raw direction stored in the private data. -/
def raw (v : Private F) := v.2.1.1
/-- Private replacement for hidden data. -/
def fill (v : Private F) := v.2.2.2.1
/-- Private padding of the local word. -/
def tail (v : Private F) := v.2.2.2.2
/-- Line direction and parameter used by the receiving player. -/
def bearing (v : Private F) : Bearing F := (raw v,v.2.2.1)
/-- Select one player's private seed. -/
def take (i : Side) (s : Seed F) := if i then s.2.2 else s.2.1

/-- Resolve the transcript role from the player index and flag. -/
def facing (i t : Bool) := if i then !t else t
/-- Replace the address of a designated role. -/
def insert (d : Bool) (x : Addr F) (p : First.Pair F) : First.Pair F :=
  if d then (p.1,x) else (x,p.2)

/-- Overwrite a filler vector with the revealed prefix. -/
def extendPast (j : Step) (x : Past F j) (z : V F) : V F :=
  fun i => if h : i.val < j.val then x ⟨i.val,h⟩ else z i

/-- Fill all unexposed prefix data using private entries. -/
def masked (j : Step) (p : First.Pair F) (w : First.Weight F) (x : Past F j) (b : Geo F) :
    Geo F := (p,w,extendPast j x b.2.2.1,b.2.2.2)
/-- Place a single address and line origin in a privately filled word. -/
def single (t : Bool) (a : Addr F) (z : V F) (b : Geo F) : Geo F :=
  (insert t a b.1,b.2.1,z,b.2.2.2)

variable (d : Control F) (i : Side)

/-- Choose the flag entry appropriate to the selected mode. -/
def flag (s : Shared F) (v : Private F) : F :=
  match play d v.1 with
  | .line => s.1.1
  | .full | .prior _ => s.1.2
  | .skip => v.2.1.2

/-- Select and mask the shared data according to the local pilot. -/
def cover (s : Shared F) (v : Private F) : Geo F :=
  match play d v.1 with
  | .line =>
    let t := bit d s.1.1
    single t (key t s.2.1) (through s.2.2.2.1 (bearing v)).1 (fill v)
  | .full => s.2
  | .prior j => masked j s.2.1 s.2.2.1 (past j s.2.2.2.1) (fill v)
  | .skip => fill v

/-- Assemble a visible prompt from shared and private data. -/
def showTo (s : Shared F) (v : Private F) : Prompt F :=
  (v.1,(raw v,flag d s v),cover d s v,tail v)

/-- Question given to a player at a specified seed. -/
def ask (s : Seed F) := showTo d s.1 (take i s)
/-- Read the pilot mode from the visible prompt. -/
def mode (v : Prompt F) := play d v.1
/-- Recover the local type bit. -/
def tag (v : Prompt F) : Bool := bit d v.2.1.2
/-- Read the visible address and challenge data. -/
def word (v : Prompt F) := v.2.2.1
/-- Read the transmitted direction. -/
def dir (v : Prompt F) := v.2.1.1
/-- Recover the requested affine line from the visible fields. -/
def atLine (v : Prompt F) : Lines F := ((word v).2.2.1,dir v)

omit [Field F] [Fintype F] in
/-- Extracting the prefix from a padded challenge recovers the specified values. -/
lemma extracted (j : Step) (x : Past F j) (z : V F) : past j (extendPast j x z) = x := by
  funext i
  exact dif_pos i.isLt

end

/-! First four coordinates suffice to recover both line parameters (sec:intermediate). -/
section

/-- Select the first four coordinates for the rank test. -/
def four : Fin 4 ↪ Step := Fin.castLEEmb (by decide)
/-- Project a direction to the four tested coordinates. -/
def head (x : V F) : Fin 4 → F := fun i => x (four i)
/-- Require a nonzero projection of the direction. -/
def regular (x : V F) := head x ≠ 0
/-- Require the two projected directions to have rank two. -/
def independent (x y : V F) :=
  regular x ∧ ¬∃ c : F, head y = c • head x

omit [Fintype F]
/-- A regular direction determines the multiplier in a scalar multiple. -/
lemma regular_eq {x : V F} (h : regular x) {a b : F} (e : a • x = b • x) : a = b := by
  have n : x ≠ 0 := fun k => h (k ▸ rfl)
  exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul,e,sub_self] :
    (a-b) • x = 0)).resolve_right n)

/-- Independent directions have no nontrivial linear dependence. -/
lemma independent_eq {x y : V F} (h : independent x y) {a b : F} (e : a • x = b • y) :
    a = 0 ∧ b = 0 := by
  by_cases k : b = 0
  · exact ⟨regular_eq h.1 (e.trans (by rw [k,zero_smul,zero_smul])),k⟩
  have m : y = (b⁻¹*a) • x := by rw [mul_smul,e,inv_smul_smul₀ k]
  exact False.elim (h.2 ⟨_,by rw [m]; rfl⟩)

/-- Two visible origins with independent directions determine both parameters. -/
lemma origin {x y z t : V F} {a b c d : F}
    (h : independent x y) (e : z-a • x = t-b • x) (f : z-c • y = t-d • y) :
    a = b ∧ c = d := by
  have u : (a-b) • x = (c-d) • y := by
    rw [sub_smul,sub_smul,← sub_eq_sub_iff_sub_eq_sub.mp e,
      ← sub_eq_sub_iff_sub_eq_sub.mp f]
  exact (independent_eq h u).imp sub_eq_zero.mp sub_eq_zero.mp

/-- A visible point and regular direction determine the line parameter. -/
lemma current {x z : V F} {a b : F} (h : regular x) (e : z-a • x = z-b • x) :
    a = b := regular_eq h (sub_right_injective e)

end

/-! The first-four-coordinate rank exceptions under the uniform law (sec:intermediate). -/
section
local notation "Pts" => (Draw.uniform (V F))

/-- Probability of one fixed four-coordinate projection. -/
def tiny : ℝ := 1/262144^4
/-- Upper bound on membership in a given one-dimensional span. -/
def thin : ℝ := 1/262144^3

/-- The projected direction is uniform over four field elements. -/
lemma coordinate (q : Fintype.card F = 2^18) (b : Fin 4 → F) :
    (Pts).E (fun y => Stage.tag (head y = b)) = tiny := by
  have h : Function.Surjective (head (F:=F)) := by
    intro z
    exact ⟨Function.extend four z 0,funext fun i => four.injective.extend_apply _ _ i⟩
  rw [Lists.push head (fun _ _ => rfl) h (fun a => Stage.tag (a = b))]
  have w (a : Fin 4 → F) : Stage.tag (a = b) = if a = b then 1 else 0 := by
    by_cases k : a = b <;> simp [Stage.tag,k]
  simp [w,Draw.uniform,Draw.E,q,tiny]
  norm_num

/-- Compute the probability of failing the single direction check. -/
theorem exceptional (q : Fintype.card F = 2^18) :
    (Pts).E (fun x => Stage.tag (¬regular x)) = tiny := by
  simpa [regular] using coordinate q (0 : Fin 4 → F)

/-- Bound the probability that the second projection lies in the first span. -/
lemma in_span (q : Fintype.card F = 2^18) (x : V F) :
    (Pts).E (fun y => Stage.tag (∃ c : F, head y = c • head x)) ≤ thin := by
  have k (y : V F) : Stage.tag (∃ c : F, head y = c • head x) ≤
      ∑ c : F, Stage.tag (head y = c • head x) := by
    by_cases h : ∃ c : F, head y = c • head x
    · obtain ⟨c,l⟩ := h
      exact (Stage.tag_le fun _ => l).trans
        (single_le_sum (f:=fun t : F => Stage.tag (head y = t • head x))
          (fun _ _ => tag_nn _) (mem_univ c))
    rw [Stage.tag,if_neg h]
    exact sum_nonneg fun _ _ => tag_nn _
  refine ((Pts).mono k).trans ?_
  rw [Draw.sum]
  simp only [coordinate q,sum_const,card_univ,nsmul_eq_mul,q]
  norm_num [thin,tiny]

/-- Bound the total exception probability for a pair of directions. -/
theorem parallel_bound (q : Fintype.card F = 2^18) :
    (Pts).E (fun x => (Pts).E fun y => Stage.tag (¬independent x y)) ≤ tiny+thin := by
  rw [← exceptional q,← (Pts).const thin,← Draw.add]
  refine (Pts).mono fun x => ?_
  have i (y : V F) : Stage.tag (¬independent x y) ≤
      Stage.tag (¬regular x)+Stage.tag (∃ c : F, head y = c • head x) := by
    by_cases a : regular x
    · by_cases k : ∃ c : F, head y = c • head x <;> simp [independent,Stage.tag,a,k]
    simp [independent,Stage.tag,a]
    split <;> norm_num
  have h := (Pts).mono i
  rw [Draw.add,Draw.const] at h
  exact h.trans (add_le_add_right (in_span q x) _)

end

/-! Three repeated-field summaries from a single 460-element answer (sec:intermediate). -/
section

/-- Allocate disjoint coordinates to transcript claims and hashes. -/
def slot : Node ⊕ Step ↪ Fin 460 where
  toFun
    | .inl i => ⟨i.val,by omega⟩
    | .inr i => ⟨154+i.val,by omega⟩
  inj' := by
    rintro (i|i) (j|j) h <;> have k := congrArg Fin.val h <;> dsimp at k
    · exact congrArg _ (Fin.ext k)
    · omega
    · omega
    · exact congrArg _ (Fin.ext (Nat.add_left_cancel k))

/-- Use the first 69 coordinates for a prefix polynomial. -/
def front : Fin 69 ↪ Fin 460 := Fin.castLEEmb (by decide)
/-- Read a full transcript from a 460-element answer. -/
def chain (a : Answer F) : Chain F := (fun i => a (slot (.inl i)),fun i => a (slot (.inr i)))
/-- Read a short coefficient report from the same answer type. -/
def report (a : Answer F) : Report F := fun i => a (front i)
/-- Store the node claims and stage hashes with zero filler. -/
def store (b : Chain F) : Answer F := Function.extend slot (Sum.elim b.1 b.2) 0
/-- Store the polynomial coefficients with zero filler. -/
def short (v : Report F) : Answer F := Function.extend front v 0

omit [Fintype F]
/-- Recover the full transcript after storage. -/
lemma read_store (b : Chain F) : chain (store b) = b := by
  exact Prod.ext (funext fun i => slot.injective.extend_apply (Sum.elim b.1 b.2) 0 (.inl i))
    (funext fun i => slot.injective.extend_apply (Sum.elim b.1 b.2) 0 (.inr i))

/-- Recover the coefficient report after storage. -/
lemma read_short (v : Report F) : report (short v) = v :=
  funext fun i => front.injective.extend_apply _ _ i

/-- Encode one scalar in the common triple alphabet. -/
def singleton (x : F) : Triple F := ((x,0),0)

/-- The single scalar encoding is injective. -/
lemma singleton_inj : Function.Injective (singleton (F:=F)) :=
  fun _ _ k => congrArg (fun a : Triple F => a.1.1) k

variable [CharP F 2] [Algebra (ZMod 2) F] (r : Root F) (e : Frame F) (c : Check)

/-- Select the comparison triple for the two pilot modes. -/
def summary (i t o : Bool) (z : Geo F) (s : F) (m n : Mode) (a : Answer F) : Triple F :=
  match m,n with
  | .line,.line => singleton (readAt s a)
  | .line,.full => if t = facing (!i) o then
      singleton (payload r e c t z.1 z.2.1 z.2.2.1 (readAt s a)) else 0
  | .full,.line => if t = facing i o then singleton (Arc.last (chain a)) else 0
  | .full,.full => singleton (Arc.init (chain a))
  | .full,.prior j => triple j (chain a)
  | .prior j,.full => supply r.sym (z.2.2.1 j) z.2.2.2 (report a)
  | _,_ => 0

/-- Keep line comparisons only when their required rank tests hold. -/
def includePair (x y : V F) : Mode → Mode → Prop
  | .line,.line => independent x y
  | .line,.full => regular x
  | .full,.line => regular y
  | _,_ => True

end

/-! Consequences of equal visible prompts (sec:intermediate). -/
variable (d : Control F) {s t : Shared F} {v x : Private F}

/-- Information common to two seeds producing the same visible prompt. -/
structure Shown (s t : Shared F) (v x : Private F) : Prop where
  pilot : play d v.1 = play d x.1
  direction : raw v = raw x
  line : play d v.1 = .line → s.1.1 = t.1.1 ∧
    s.2.2.2.1-v.2.2.1 • raw v = t.2.2.2.1-x.2.2.1 • raw v
  full : play d v.1 = .full → s.1.2 = t.1.2 ∧ s.2 = t.2

omit [Fintype F]
/-- Equal prompts imply all the mode-specific shared data conditions. -/
lemma on_screen (h : showTo d s v = showTo d t x) : Shown d s t v x := by
  have k := congrArg Prod.fst h
  change v.1 = x.1 at k
  have l := congrArg dir h
  change raw v = raw x at l
  have f := congrArg (fun q => q.2.1.2) h
  change flag d s v = flag d t x at f
  have a := congrArg word h
  change cover d s v = cover d t x at a
  refine ⟨congrArg _ k,l,?_,?_⟩
  · intro b
    have m := congrArg (fun z => z.2.2.1) a
    simpa only [flag,cover,← k,b,single,Wide.through,bearing,← l] using And.intro f m
  · intro b
    simpa only [flag,cover,← k,b] using And.intro f a

namespace Shown
variable {d} {y w : Private F} (h : Shown d s t v x) (k : Shown d s t w y)
include h k

/-- Two equal pairs of line prompts determine both parameters under the rank condition. -/
lemma lines (a : play d v.1 = .line) (b : play d w.1 = .line)
    (i : independent (raw v) (raw w)) :
    v.2.2.1 = x.2.2.1 ∧ w.2.2.1 = y.2.2.1 :=
  origin i (h.line a).2 (k.line b).2

/-- A regular line prompt and a full prompt determine all data needed for alignment. -/
lemma aligned (a : play d v.1 = .line) (b : play d w.1 = .full)
    (i : regular (raw v)) :
    s.1.1 = t.1.1 ∧ s.1.2 = t.1.2 ∧ s.2 = t.2 ∧ v.2.2.1 = x.2.2.1 := by
  obtain ⟨g,l⟩ := h.line a
  obtain ⟨m,n⟩ := k.full b
  rw [n] at l
  exact ⟨g,m,n,current i l⟩

end Shown

end MIPStar.GapFormal.ScalePrice.First.Slot
