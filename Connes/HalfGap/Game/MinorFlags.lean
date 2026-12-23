import Connes.HalfGap.Base
import Connes.HalfGap.Game.ChipPattern
import Connes.HalfGap.Game.ChipProducts
import Connes.HalfGap.Game.ChipRow
import Connes.HalfGap.Game.Condition
import Connes.HalfGap.Game.FormValue
import Connes.HalfGap.Game.Interpolate
import Connes.HalfGap.Game.Local
import Connes.HalfGap.Game.Size
import Connes.HalfGap.Game.Splice
import Connes.HalfGap.Lemmas.FlagBounds

/-! Evaluate the three rank flags using the six head minors. -/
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
open First.Slot (Control Prompt Private Shared Pad)

section
variable [Fintype F] [CharP F 2] (r : Root F)
variable {f : X → F}

omit [CharP F 2] [Fintype F] in
/-- The square and multiply step advances the exponent by one binary digit (sec:packing). -/
private lemma next (x : F) (n : ℕ) :
    x^(2^(n+1)-1) * x^(2^(n+1)-1) * x = x^(2^(n+2)-1) := by
  rw [← pow_add,← pow_succ]
  congr 1
  have : 0 < 2^(n+1) := by positivity
  rw [pow_succ 2 (n+1)]
  omega

include r in
omit [Fintype F] [CharP F 2] in
/-- Compute a power with exponent one less than a power of two by repeated squaring and
multiplication (sec:packing). -/
lemma raise (h : Seen a f) (n : ℕ) :
    Can a (n*2) (fun b => Seen b (fun x => f x ^ (2^(n+1)-1))) := by
  induction n with
  | zero =>
    exact Can.pure fun _ k => (h.mono k).congr fun x => by simp
  | succ n ih =>
    rw [Nat.succ_mul]
    refine ih.seq fun b hb g => ?_
    refine (g.mul r g).seq (n:=1) fun c hc t => ?_
    exact (t.mul r (h.mono (hb.trans hc))).map fun _ _ u => u.congr (fun x => next (f x) n)

include r in
/-- Test for a nonzero element using the field size and 34 products (sec:packing). -/
lemma nonzero (q : Fintype.card F = 2^18) (h : Seen a f) :
    Can a (34*1) (fun b => Lookup b (fun x => decide (f x ≠ 0))) := by
  refine (raise r h 17).map fun _ _ k => Lookup.bool (k.congr ?_)
  intro x
  change f x ^ (2^18-1) = _
  by_cases e : f x = 0
  · simp [e]
  simp only [decide_eq_true_eq,if_pos e,← q]
  exact FiniteField.pow_card_sub_one_eq_one _ e
end

section
variable [Fintype F] [CharP F 2] (r : Root F)
variable {n : ℕ}

omit [Fintype F] [CharP F 2] in
/-- The product of binary field elements is binary (sec:packing). -/
lemma prod_bits {f : I → F} [Fintype I] (h : ∀ i, f i ^ 2 = f i) :
    (∏ i, f i)^2 = ∏ i, f i := by
  rw [← prod_pow]
  exact prod_congr rfl fun i _ => h i

include r in
omit [Fintype F] in
omit [CharP F 2] in
/-- Multiply a nonempty family of bits with one cell per multiplication (sec:packing). -/
lemma binary_product {z : Fin (n+1) → X → F} (h : ∀ i, Seen a (z i))
    (k : ∀ i x, z i x ^ 2 = z i x) :
    Can a n (fun b => Seen b (fun x => ∏ i, z i x)) := by
  induction n with
  | zero =>
    refine Can.pure fun b l => ((h 0).mono l).congr fun x => ?_
    exact (Fin.prod_univ_one (fun i => z i x)).symm
  | succ n ih =>
    have t := ih (z:=fun i => z i.succ) (fun i => h i.succ) (fun i => k i.succ)
    refine t.seq (n:=1) fun b l u => ?_
    have g := ((h 0).mono l).bitMul r u (k 0) (fun x => prod_bits fun i => k i.succ x)
    exact g.map fun _ _ w => w.congr fun x => (Fin.prod_univ_succ (fun i => z i x)).symm

omit [Fintype F] [CharP F 2] in
/-- Use the all-zero indicator to test whether a vector is nonzero (sec:packing). -/
lemma detect {u : X → Fin (n+1) → F}
    (h : Seen a (fun x => ∏ i, if u x i = 0 then (1:F) else 0)) :
    Lookup a (fun x => decide (u x ≠ 0)) := by
  refine Lookup.bool (((Seen.const 1).sub h).congr fun x => ?_)
  by_cases e : u x = 0
  · simp [e]
  obtain ⟨i,k⟩ := Function.ne_iff.mp e
  rw [prod_eq_zero (mem_univ i) (if_neg k),sub_zero,decide_eq_true e,if_pos rfl]
end

section
variable [Fintype F] [CharP F 2] (r : Root F)

include r in
/-- Assemble a vector nonzero test from scalar nonzero tests and binary gates (sec:packing). -/
lemma test {n : ℕ} {u : X → Fin (n+1) → F}
    (q : Fintype.card F = 2^18) (h : View a u) :
    Can a ((n+1)*(34*1)+n) (fun b => Lookup b (fun x => decide (u x ≠ 0))) := by
  let R (i : Fin (n+1)) (b : Bank F X) := Lookup b (fun x => decide (u x i ≠ 0))
  have v := Can.each (R:=R) fun i => nonzero r q (h.atIndex i).seen
  rw [Fintype.card_fin] at v
  refine v.seq fun b _ k => ?_
  let z (i : Fin (n+1)) (x : X) : F := if u x i = 0 then 1 else 0
  have l (i) : Seen b (z i) := by
    refine (k i (fun x => if x then 0 else 1)).congr fun x => ?_
    by_cases w : u x i = 0 <;> simp [z,w]
  have t := binary_product r l (by intro i x; unfold z; split <;> simp)
  exact t.map fun _ _ j => detect j

/-- Pairs of distinct projected coordinates in increasing order (sec:packing). -/
abbrev IndexPair := {p : Fin 4 × Fin 4 // p.1 < p.2}

/-- Enumerate the six ordered pairs of the four projected coordinates (sec:packing). -/
def order : Fin 6 ≃ IndexPair :=
  Fintype.equivOfCardEq (by decide)

/-- Compute the determinant for each pair of coordinates (sec:packing). -/
def minors (u v : V F) (i : Fin 6) :=
  let p := (order i).val
  Slot.head u p.1 * Slot.head v p.2 - Slot.head u p.2 * Slot.head v p.1
end

section
open First.Slot (head independent regular)
variable {u v : V F}

/-- Vanishing of all six minors forces all cross products to agree (sec:packing). -/
lemma cross (h : minors u v = 0) (i j : Fin 4) :
    Slot.head u i * Slot.head v j = Slot.head u j * Slot.head v i := by
  have k (l m : Fin 4) (p : l < m) :
      Slot.head u l * Slot.head v m = Slot.head u m * Slot.head v l := by
    have g := congrFun h (order.symm ⟨(l,m),p⟩)
    simp only [minors,Equiv.apply_symm_apply,Pi.zero_apply] at g
    exact sub_eq_zero.mp g
  rcases lt_trichotomy i j with e|e|e
  · exact k _ _ e
  · rw [e]
  exact (k _ _ e).symm

/-- A nonzero minor characterizes independence of the two projected directions (sec:packing). -/
lemma rank : Slot.independent u v ↔ minors u v ≠ 0 := by
  constructor
  · rintro ⟨h,k⟩ e
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    change Slot.head u i ≠ 0 at hi
    refine k ⟨Slot.head v i / Slot.head u i,funext fun j => ?_⟩
    rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hi,mul_comm,
      cross e,mul_comm]
  · intro h
    constructor
    · intro e
      apply h
      funext i
      simp [minors,e]
    · rintro ⟨c,k⟩
      apply h
      funext i
      simp only [minors,k,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
      ring
end

section
variable [Fintype F] [CharP F 2] (r : Root F)
variable {u v : X → V F}

omit [Fintype F] [CharP F 2] in
/-- Read the first four coordinates by a linear projection (sec:packing). -/
lemma head (h : View a u) : View a (fun x => Slot.head (u x)) :=
  View.array fun i => h.atIndex (Slot.four i)

include r in
omit [Fintype F] [CharP F 2] in
/-- Compute all six determinants using twelve field products (sec:packing). -/
lemma determinants (h : View a u) (k : View a v) :
    Can a (12*1) (fun b => View b (fun x => minors (u x) (v x))) := by
  let z (i : Fin 6) x := minors (u x) (v x) i
  have l (i : Fin 6) : Can a (2*1) (fun b => Seen b (z i)) := by
    let p := (order i).val
    have f := ((head h).atIndex p.1).seen.mul r ((head k).atIndex p.2).seen
    have g := ((head h).atIndex p.2).seen.mul r ((head k).atIndex p.1).seen
    exact (f.pair g).map fun _ _ t => t.1.sub t.2
  exact (Can.each (R:=fun i b => Seen b (z i)) l).map fun _ _ t => View.fields t
variable (q : Fintype.card F = 2^18)
include r q

/-- Test one projected direction for nonzero (sec:packing). -/
lemma regular (h : View a u) :
    Can a (4*(34*1)+3) (fun b => Lookup b (fun x => decide (Slot.regular (u x)))) :=
  (test r (n:=3) q (head h)).map fun _ _ l => l.congr fun x => by simp [Slot.regular]

/-- Compute the joint rank test by detecting a nonzero determinant (sec:packing). -/
lemma rank_seen (h : View a u) (k : View a v) :
    Can a (12*1+6*(34*1)+5)
      (fun b => Lookup b (fun x => decide (Slot.independent (u x) (v x)))) := by
  refine (determinants r h k).seq (n:=6*(34*1)+5) fun b _ t => ?_
  exact (test r (n:=5) q t).map fun _ _ l => l.congr fun x => by simp [rank]
end

section
variable [Fintype F] [CharP F 2] (r : Root F)
variable {u v : X → V F}

/-- Record the two regularity flags and joint rank flag (sec:packing). -/
abbrev Ranks := Bool × Bool × Bool

/-- Evaluate the three flags on the two physical directions (sec:packing). -/
def ranks (u v : V F) : Ranks :=
  (decide (Slot.independent u v),decide (Slot.regular u),decide (Slot.regular v))

include r in
/-- Make arbitrary lookups of the three rank flags available (sec:packing). -/
theorem ranks_seen (q : Fintype.card F = 2^18) (h : View a u) (k : View a v) :
    Can a (488*1+23) (fun b => Lookup b (fun x => ranks (u x) (v x))) := by
  have g := (rank_seen r q h k).pair ((regular r q h).pair (regular r q k))
  refine g.seq (n:=12) ?_
  rintro b _ ⟨x,y,z⟩
  have d := y.pair r z
  rw [Fintype.card_bool] at d
  refine d.seq (n:=8) ?_
  intro c l w
  have t := (x.mono l).pair r w
  rw [Fintype.card_prod,Fintype.card_bool] at t
  exact t

end
end MIPStar.GapFormal.HalfGap.Cable
end

/-! Compute the seven candidates and select one using the rank and mode flags. -/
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
open First.Slot (Control Prompt Private Shared Pad)

section
variable [Fintype F] [CharP F 2] (r : Root F)
variable (d : Control F) {s : X → Slot.Seed F} (i : Side)

/-- Pilot classes and two shared type bits (sec:packing). -/
abbrev Panel := (Kind × Kind) × Bool × Bool

/-- Complete finite control data including the rank flags (sec:packing). -/
abbrev Stamp := Panel × Ranks

/-- Read the specified player's pilot choice (sec:packing). -/
def mode (s : Slot.Seed F) := Slot.play d (Slot.take i s).1

/-- Type bit from the common line flag (sec:packing). -/
def tag (s : Slot.Seed F) := Slot.bit d s.1.1.1

/-- Type bit from the common full or prefix flag (sec:packing). -/
def axis (s : Slot.Seed F) := Slot.bit d s.1.1.2

/-- Collect the two pilot classes, both type bits and all three rank flags (sec:packing). -/
def stamp (s : Slot.Seed F) : Stamp :=
  (((kind (mode d false s),kind (mode d true s)),tag d s,axis d s),
    ranks (Slot.raw s.2.1) (Slot.raw s.2.2))

/-- Read the local mode class of a specified player (sec:packing). -/
def own (z : Stamp) := if i then z.1.1.2 else z.1.1.1

/-- Determine whether to retain the comparison under the rank rules (sec:packing). -/
def live (z : Stamp) : Bool :=
  match z.1.1.1,z.1.1.2 with
  | .line,.line => z.2.1
  | .line,.full => z.2.2.1
  | .full,.line => z.2.2.2
  | _,_ => true

/-- Require the control lookups used to select the physical comparison (sec:packing). -/
def Active (a : Bank F X) (d : Control F) (s : X → Slot.Seed F) :=
  (∀ j, Lookup a (fun x => mode d j (s x))) ∧ Lookup a (fun x => stamp d (s x))

omit [Fintype F] [CharP F 2] in
/-- The control data recover the player's mode class (sec:packing). -/
lemma owns (s : Slot.Seed F) : own i (stamp d s) = kind (mode d i s) := by
  cases i <;> rfl

omit [Fintype F] [CharP F 2] in
/-- The retention bit agrees exactly with the slot's rank condition (sec:packing). -/
lemma live_iff (s : Slot.Seed F) : live (stamp d s) = true ↔ Slot.keep d s := by
  simp only [live,stamp,mode,Slot.take,Bool.false_eq_true,if_false,if_true,Slot.keep]
  cases Slot.play d s.2.1.1 <;> cases Slot.play d s.2.2.1 <;>
    simp [kind,Slot.includePair,ranks]
end

section
variable [Fintype F] [CharP F 2] (r : Root F)
variable (d : Control F) {s : X → Slot.Seed F} (i : Side)

omit [Fintype F] [CharP F 2] in
/-- Existing control lookups survive enlargement (sec:packing). -/
lemma Active.mono (h : Active a d s) (l : a ≤ b) : Active b d s :=
  ⟨fun i => (h.1 i).mono l,h.2.mono l⟩

omit [Fintype F] [CharP F 2] in
/-- Read the combination of a pilot class and line flag (sec:packing). -/
lemma Active.line (h : Active a d s) :
    Lookup a (fun x => (kind (mode d i (s x)),tag d (s x))) :=
  (h.2.map (fun z => (own i z,z.1.2.1))).congr fun x =>
    Prod.ext (owns d i (s x)) rfl

include r in
omit [Fintype F] in
/-- Combine pilot, type and rank information using 596 binary products (sec:packing). -/
lemma controls (u : Lookup a (fun x => mode d false (s x)))
    (v : Lookup a (fun x => mode d true (s x))) (l : Lookup a (fun x => tag d (s x)))
    (m : Lookup a (fun x => axis d (s x)))
    (k : Lookup a (fun x => ranks (Slot.raw (s x).2.1) (Slot.raw (s x).2.2))) :
    Can a 596 (fun b => Active b d s) := by
  have modes := (u.map kind).pair r (v.map kind)
  have bits := l.pair r m
  rw [kinds] at modes
  rw [Fintype.card_bool] at bits
  refine (modes.pair bits).seq (n:=576) ?_
  rintro b hb ⟨w,y⟩
  have g := w.pair r y
  rw [Fintype.card_prod,Fintype.card_prod,kinds,Fintype.card_bool] at g
  refine g.seq (n:=512) ?_
  intro c hc t
  have z := t.pair r (k.mono (hb.trans hc))
  simp only [Fintype.card_prod,kinds,Fintype.card_bool] at z
  refine z.map fun _ hd p => ⟨?_,p⟩
  intro i
  cases i
  · exact u.mono (hb.trans (hc.trans hd))
  · exact v.mono (hb.trans (hc.trans hd))
end

section

/-- Seven possible nontrivial comparison outputs (sec:packing). -/
inductive Branch where
  | point
  | payload (d : Bool)
  | last
  | first
  | triple
  | reply
  deriving Fintype, DecidableEq

/-- Count the seven candidate outputs (sec:packing). -/
lemma branches : Fintype.card Branch = 7 := by decide

/-- Choose a branch or no comparison from the two modes and type bits (sec:packing). -/
def route (i t o : Bool) : Kind → Kind → Option Branch
  | .line,.line => some .point
  | .line,.full => if t = Slot.facing (!i) o then some (.payload t) else none
  | .full,.line => if t = Slot.facing i o then some .last else none
  | .full,.full => some .first
  | .full,.prior => some .triple
  | .prior,.full => some .reply
  | _,_ => none

/-- Read a candidate triple with a zero default (sec:packing). -/
def lookup (f : Branch → Triple F) : Option Branch → Triple F
  | none => 0
  | some j => f j

/-- Express branch selection as a sum of masked values (sec:packing). -/
lemma look (f : Branch → Triple F) (w : Option Branch) :
    (∑ j, if w = some j then f j else 0) = lookup f w := by
  cases w <;> simp [lookup]
variable [Fintype F] [CharP F 2] (r : Root F)

include r in
/-- Select the three coordinates of a branch using 21 products (sec:packing). -/
lemma dispatch {t : X → Option Branch} {f : X → Branch → Triple F}
    (h : Lookup a t) (k : ∀ j, View a (fun x => f x j)) :
    Can a (21*1) (fun b => View b (fun x => lookup (f x) (t x))) := by
  let v (j : Branch) (x : X) : Triple F := if t x = some j then f x j else 0
  have c (j) : Can a (3*1) (fun b => View b (v j)) := by
    refine (choose r Width.receipt h (· = some j) (k j) (View.const 0)).map ?_
    exact fun _ _ p => p.congr fun x => by by_cases e : t x = some j <;> simp [v,e]
  have u := Can.each (R:=fun j b => View b (v j)) c
  rw [branches] at u
  exact u.map fun _ _ l => (View.sum (z:=v) l).congr fun x => look _ _
end

section
variable [Fintype F] [CharP F 2] (r : Root F)
variable [Algebra (ZMod 2) F] (e : Frame F) (c : Check) (d : Control F) (i : Side)
    {s : X → Slot.Seed F} {y : X → Answer F}
open Wide (readAt)
open Slot (singleton)

/-- Candidate comparison triples from one slot reply (sec:packing). -/
def options (z : Geo F) (p : F) (m n : Mode) (y : Answer F) : Branch → Triple F
  | .point => singleton (readAt p y)
  | .payload t => singleton (First.payload r e c t z.1 z.2.1 z.2.2.1 (readAt p y))
  | .last => singleton (Arc.last (Slot.chain y))
  | .first => singleton (Arc.init (Slot.chain y))
  | .triple => Stage.triple (stage n) (Slot.chain y)
  | .reply => Stage.supply r.sym (z.2.2.1 (stage m)) z.2.2.2 (Slot.report y)

/-- The routing table gives the correct summary for each pilot pair (sec:packing). -/
lemma routes (t o : Bool) (z : Geo F) (p : F) (m n : Mode) (y : Answer F) :
    lookup (options r e c z p m n y) (route i t o (kind m) (kind n)) =
      Slot.summary r e c i t o z p m n y := by
  cases m <;> cases n <;> try rfl
  · by_cases h : t = Slot.facing (!i) o <;> simp [route,kind,Slot.summary,h,lookup,options]
  · by_cases h : t = Slot.facing i o <;> simp [route,kind,Slot.summary,h,lookup,options]

/-- Suppress all branches when the rank condition fails (sec:packing). -/
def selectBranch (z : Stamp) :=
  if live z then route i z.1.2.1 z.1.2.2 (own i z) (own (!i) z) else none

/-- Compute the list of candidates at the actual seed and reply (sec:packing). -/
def candidates (s : Slot.Seed F) (y : Answer F) :=
  options r e c s.1.2 (Slot.take i s).2.2.1 (mode d i s) (mode d (!i) s) y

/-- Evaluate the specified side of the physical comparison (sec:packing). -/
def actual (s : Slot.Seed F) (y : Answer F) :=
  let z := Slot.actual r e c d s
  if i then z.2 y else z.1 y
end

section
variable [Fintype F] [CharP F 2] (r : Root F)
variable [Algebra (ZMod 2) F] (e : Frame F) (c : Check) (d : Control F) (i : Side)
    {s : X → Slot.Seed F} {y : X → Answer F}

/-- The stamped index selects the actual offer from the candidates (sec:packed). -/
lemma selected (s : Slot.Seed F) (y : Answer F) :
    lookup (candidates r e c d i s y) (selectBranch i (stamp d s)) =
    actual r e c d i s y := by
  rw [selectBranch,owns,owns,actual,Slot.actual]
  by_cases h : Slot.keep d s
  · rw [if_pos ((live_iff d s).mpr h),if_pos h,candidates,routes]
    cases i <;> rfl
  rw [if_neg (mt (live_iff d s).mp h),if_neg h]
  cases i <;> rfl

/-- Route the selected offer using 21 controlled choices (sec:packed). -/
lemma output (l : Active a d s) (k : ∀ j, View a (fun x => candidates r e c d i (s x) (y x) j)) :
    Can a (21*1) (fun b => View b (fun x => actual r e c d i (s x) (y x))) := by
  have u := dispatch r (f:=fun x => candidates r e c d i (s x) (y x))
    (l.2.map (selectBranch i)) k
  exact u.map fun _ _ p => p.congr (fun x => selected r e c d i (s x) (y x))

omit [CharP F 2] [Fintype F] [Algebra (ZMod 2) F] in
/-- A visible point also gives its singleton representation (sec:packed). -/
lemma point {f : X → F} (h : Seen a f) : View a (fun x => Slot.singleton (f x)) :=
  (h.view.pair (View.const _)).pair (View.const _)
end

section
variable [Fintype F] [CharP F 2] (r : Root F)
variable [Algebra (ZMod 2) F] (e : Frame F) (c : Check) (d : Control F) (i : Side)
    {s : X → Slot.Seed F} {y : X → Answer F}
open Wide (readAt)
variable {p : X → F} {m n : X → Mode} {z : X → Geo F}

/-- Compute every candidate for the old comparison before selecting one (sec:packing). -/
lemma compute (k : Lookup a m) (l : Lookup a n) (h : (geo e).Has a z)
    (f : Ready a r e (fun x => (z x).1) (fun x => (z x).2.2.1))
    (g : Seen a p) (u : View a y) :
    Can a (3209) (fun b => ∀ j, View b (fun x =>
      options r e c (z x) (p x) (m x) (n x) (y x) j)) := by
  have w := (geo_full e).get h
  have grid (i) : Stored a (fun x => (z x).2.2.1 i) := Input.stored h.snd.snd.fst i
  let line (x : X) := readAt (p x) (y x)
  have rel : Can a (459*1) (fun b => Seen b line) := horner r g u
  have z₁ := (full r u l).pair (supply_seen r u w.snd.snd.snd k w.snd.snd.fst)
  rw [show 3209 = 459*1+(459*1+290*1)+(2001) by decide]
  refine (rel.pair z₁).seq (n:=2001) ?_
  rintro b hb ⟨t,firsts,j⟩
  have v := packed_values r e c (p:=fun x => (z x).1)
    (z:=fun x => (z x).2.2.1) (fun i => (grid i).mono hb) (h.fst.mono hb)
    ⟨f.1.trans hb,f.2.trans hb⟩ (w.snd.fst.mono hb) t
  refine v.map ?_
  intro b' l' out branch
  have raw := chain (u.mono (hb.trans l'))
  cases branch with
  | point => exact point (t.mono l')
  | payload i => exact point (out i)
  | last => exact point (raw.fst.atIndex (Fin.last 153)).seen
  | first => exact point (raw.fst.atIndex 0).seen
  | triple => exact firsts.mono l'
  | reply => exact j.mono l'

end
end MIPStar.GapFormal.HalfGap.Cable
end
