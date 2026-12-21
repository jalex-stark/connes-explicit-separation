import Connes.GapFormal.WiringCover

/-! costcircuit.tex. Exactly 721 products for the geometry selectors. -/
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

section
variable {m : X → Mode} {t : X → Bool} {s v : X → Geo F} {u : X → V F} {y : X → F}

section

include r in
/-- Select the challenge coordinates using 153 field products (sec:packing). -/
lemma choose_z (l : Lookup a m) (h : View a s) (k : View a v) :
    Can a (153*4) (fun b => View b (fun x i =>
      if shown i (m x) then (s x).2.2.1 i else (v x).2.2.1 i)) := by
  let R (i : Step) b := Seen b (fun x =>
    if shown i (m x) then (s x).2.2.1 i else (v x).2.2.1 i)
  have g := Can.each (R:=R) fun i => scalar r l (shown i)
    (h.snd.snd.fst.atIndex i).seen (k.snd.snd.fst.atIndex i).seen
  exact g.map fun _ _ f => View.fields f

include r in
/-- Assemble the geometry fields with 721 products (sec:packing). -/
lemma merge_seen (l : Lookup a m) (q : Lookup a (fun x => (kind (m x),t x)))
    (h : View a s) (k : View a v) :
    Can a (721*4) (fun b => View b (fun x => merge (m x) (t x) (s x) (v x))) := by
  have u := choose r Width.addr q (address false) h.fst.fst k.fst.fst
  have f := choose r Width.addr q (address true) h.fst.snd k.fst.snd
  have w := choose r Width.weight l sharedWeight h.snd.fst k.snd.fst
  have z := choose_z r l h k
  have y := choose r (Width.arr 69) l (· = .full) h.snd.snd.snd k.snd.snd.snd
  refine ((u.pair f).pair (w.pair (z.pair y))).map fun b _ g => ?_
  have last : View b (fun x => if m x = .full then (s x).2.2.2 else (v x).2.2.2) := by
    refine g.2.2.2.congr fun x => ?_
    by_cases e : m x = .full <;> simp [e]
  exact (g.1.1.pair g.1.2).pair (g.2.1.pair (g.2.2.1.pair last))

end

/-! Form and enable the private shift only for line mode. -/

include r in
/-- Compute and conditionally apply the private line translation (sec:packing). -/
lemma shift_seen (l : Lookup a m) (h : View a s) (f : Seen a y) (k : View a u) :
    Can a (306*4) (fun b => View b (fun x => shifted (m x) (s x) (y x) (u x))) := by
  refine (scaled r (Width.arr 153) f k).seq (n:=153*4) ?_
  intro b hb g
  have v := h.mono hb
  have z := v.snd.snd.fst
  have d := choose r (Width.arr 153) (l.mono hb) (fun i => kind i = .line) (z.sub g) z
  refine d.map fun c hc p => ((v.fst.mono hc).pair
    ((v.snd.fst.mono hc).pair (p.pair (v.snd.snd.snd.mono hc)))).congr ?_
  intro x
  by_cases e : kind (m x) = .line <;> simp [shifted,e]

variable {w : X → Shared F} {p : X → Private F} (d : Control F)

include r in
/-- Compute the displayed geometry from shared and private fields (sec:packing). -/
lemma cover_seen (l : Lookup a (fun x => Slot.play d (p x).1))
    (q : Lookup a (fun x => (kind (Slot.play d (p x).1),Slot.bit d (w x).1.1)))
    (h : View a w) (k : View a p) :
    Can a (1027*4) (fun b => View b (fun x => Slot.cover d (w x) (p x))) := by
  have z := shift_seen r l h.snd k.snd.snd.fst.seen k.snd.fst.fst
  refine z.seq (n:=721*4) ?_
  intro b hb g
  have v := merge_seen r (l.mono hb) (q.mono hb) g (k.snd.snd.snd.fst.mono hb)
  exact v.map fun _ _ f => f.congr (fun x => covers d (w x) (p x))

end

/-! Two multiplications select the observed type field. -/
section
variable {w : X → Shared F} {p : X → Private F} (d : Control F)

include r in
/-- Choose one of the three candidate flag entries using two products (sec:packing). -/
lemma flag_seen (l : Lookup a (fun x => Slot.play d (p x).1))
    (h : View a w) (k : View a p) :
    Can a 8 (fun b => Seen b (fun x => Slot.flag d (w x) (p x))) := by
  have u := scalar r l (· = .skip) k.snd.fst.snd.seen h.fst.snd.seen
  refine u.seq (n:=4) fun b hb s =>
    (scalar r (l.mono hb) (· = .line) (h.fst.fst.seen.mono hb) s).map ?_
  intro c _ f
  refine f.congr fun x => ?_
  unfold Slot.flag
  cases Slot.play d (p x).1 <;> simp

include r in
/-- Compute the full local question using 1029 field products (sec:packing). -/
lemma visit (l : Lookup a (fun x => Slot.play d (p x).1))
    (q : Lookup a (fun x => (kind (Slot.play d (p x).1),Slot.bit d (w x).1.1)))
    (h : View a w) (k : View a p) :
    Can a (1029*4) (fun b => View b (fun x => Slot.showTo d (w x) (p x))) := by
  refine ((flag_seen r d l h k).pair (cover_seen r d l q h k)).map fun b t f => ?_
  have z := k.mono t
  exact z.fst.pair ((z.snd.fst.fst.pair f.1.view).pair (f.2.pair z.snd.snd.snd.snd))

end

/-! Seventeen squarings and seventeen products detect nonzero entries (sec:packing). -/
section
variable {f : X → F}

omit [CharP F 2] [Fintype F] in
/-- The square and multiply step advances the exponent by one binary digit. -/
private lemma next (x : F) (n : ℕ) :
    x^(2^(n+1)-1) * x^(2^(n+1)-1) * x = x^(2^(n+2)-1) := by
  rw [← pow_add,← pow_succ]
  congr 1
  have : 0 < 2^(n+1) := by positivity
  rw [pow_succ 2 (n+1)]
  omega

include r in
/-- Compute a power with exponent one less than a power of two by repeated squaring and
multiplication. -/
lemma raise (h : Seen a f) (n : ℕ) :
    Can a (n*8) (fun b => Seen b (fun x => f x ^ (2^(n+1)-1))) := by
  induction n with
  | zero =>
    exact Can.pure fun _ k => (h.mono k).congr fun x => by simp
  | succ n ih =>
    rw [Nat.succ_mul]
    refine ih.seq fun b hb g => ?_
    refine (g.mul r g).seq (n:=4) fun c hc t => ?_
    exact (t.mul r (h.mono (hb.trans hc))).map fun _ _ u => u.congr (fun x => next (f x) n)

include r in
/-- Test for a nonzero element using the field size and 34 products. -/
lemma nonzero (q : Fintype.card F = 2^18) (h : Seen a f) :
    Can a (34*4) (fun b => Lookup b (fun x => decide (f x ≠ 0))) := by
  refine (raise r h 17).map fun _ _ k => Lookup.bool (k.congr ?_)
  intro x
  change f x ^ (2^18-1) = _
  by_cases e : f x = 0
  · simp [e]
  simp only [decide_eq_true_eq,if_pos e,← q]
  exact FiniteField.pow_card_sub_one_eq_one _ e

end

/-! Binary product for ORs of nonzero tests (sec:packing). -/
section
variable {n : ℕ}

omit [Fintype F] [CharP F 2] in
/-- The product of binary field elements is binary. -/
lemma prod_bits {f : I → F} [Fintype I] (h : ∀ i, f i ^ 2 = f i) :
    (∏ i, f i)^2 = ∏ i, f i := by
  rw [← prod_pow]
  exact prod_congr rfl fun i _ => h i

include r in
omit [Fintype F] in
/-- Multiply a nonempty family of bits with one cell per multiplication. -/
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
/-- Use the all-zero indicator to test whether a vector is nonzero. -/
lemma detect {u : X → Fin (n+1) → F}
    (h : Seen a (fun x => ∏ i, if u x i = 0 then (1:F) else 0)) :
    Lookup a (fun x => decide (u x ≠ 0)) := by
  refine Lookup.bool (((Seen.const 1).sub h).congr fun x => ?_)
  by_cases e : u x = 0
  · simp [e]
  obtain ⟨i,k⟩ := Function.ne_iff.mp e
  rw [prod_eq_zero (mem_univ i) (if_neg k),sub_zero,decide_eq_true e,if_pos rfl]

end

/-! Testing a vector for nonzero with n−1 gate OR (sec:packing). -/

include r in
/-- Assemble a vector nonzero test from scalar nonzero tests and binary gates. -/
lemma test {n : ℕ} {u : X → Fin (n+1) → F}
    (q : Fintype.card F = 2^18) (h : View a u) :
    Can a ((n+1)*(34*4)+n) (fun b => Lookup b (fun x => decide (u x ≠ 0))) := by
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

/-- Pairs of distinct projected coordinates in increasing order. -/
abbrev IndexPair := {p : Fin 4 × Fin 4 // p.1 < p.2}

/-- Enumerate the six ordered pairs of the four projected coordinates. -/
def order : Fin 6 ≃ IndexPair :=
  Fintype.equivOfCardEq (by decide)

/-- Compute the determinant for each pair of coordinates. -/
def minors (u v : V F) (i : Fin 6) :=
  let p := (order i).val
  Slot.head u p.1 * Slot.head v p.2 - Slot.head u p.2 * Slot.head v p.1

end

/-! Six ordered minors characterize the truncated rank test. -/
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
lemma rank : independent u v ↔ minors u v ≠ 0 := by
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

/-! Cost of testing both directions and their joint rank (sec:packing). -/
variable [Fintype F] [CharP F 2] (r : Root F)

section
variable {u v : X → V F}

section

omit [Fintype F] [CharP F 2] in
/-- Read the first four coordinates by a linear projection. -/
lemma head (h : View a u) : View a (fun x => Slot.head (u x)) :=
  View.array fun i => h.atIndex (Slot.four i)

include r in
/-- Compute all six determinants using twelve field products. -/
lemma determinants (h : View a u) (k : View a v) :
    Can a (12*4) (fun b => View b (fun x => minors (u x) (v x))) := by
  let z (i : Fin 6) x := minors (u x) (v x) i
  have l (i : Fin 6) : Can a (2*4) (fun b => Seen b (z i)) := by
    let p := (order i).val
    have f := ((head h).atIndex p.1).seen.mul r ((head k).atIndex p.2).seen
    have g := ((head h).atIndex p.2).seen.mul r ((head k).atIndex p.1).seen
    exact (f.pair g).map fun _ _ t => t.1.sub t.2
  exact (Can.each (R:=fun i b => Seen b (z i)) l).map fun _ _ t => View.fields t

variable (q : Fintype.card F = 2^18)
include r q

/-- Test one projected direction for nonzero. -/
lemma regular (h : View a u) :
    Can a (4*(34*4)+3) (fun b => Lookup b (fun x => decide (Slot.regular (u x)))) :=
  (test r (n:=3) q (head h)).map fun _ _ l => l.congr fun x => by simp [Slot.regular]

/-- Compute the joint rank test by detecting a nonzero determinant. -/
lemma rank_seen (h : View a u) (k : View a v) :
    Can a (12*4+6*(34*4)+5)
      (fun b => Lookup b (fun x => decide (Slot.independent (u x) (v x)))) := by
  refine (determinants r h k).seq (n:=6*(34*4)+5) fun b _ t => ?_
  exact (test r (n:=5) q t).map fun _ _ l => l.congr fun x => by simp [rank]

end

/-! An eight-way table of rank flags (sec:packing). -/

/-- Record the two regularity flags and joint rank flag. -/
abbrev Ranks := Bool × Bool × Bool

/-- Evaluate the three flags on the two physical directions. -/
def ranks (u v : V F) : Ranks :=
  (decide (Slot.independent u v),decide (Slot.regular u),decide (Slot.regular v))

include r in
/-- Make arbitrary lookups of the three rank flags available. -/
theorem ranks_seen (q : Fintype.card F = 2^18) (h : View a u) (k : View a v) :
    Can a (488*4+23) (fun b => Lookup b (fun x => ranks (u x) (v x))) := by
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

/-! The two mode classes, two type bits and three rank flags (sec:packing). -/
variable (d : Control F) {s : X → Slot.Seed F} (i : Side)

section

/-- Pilot classes and two shared type bits. -/
abbrev Panel := (Kind × Kind) × Bool × Bool
/-- Complete finite control data including the rank flags. -/
abbrev Stamp := Panel × Ranks

/-- Read the specified player's pilot choice. -/
def mode (s : Slot.Seed F) := Slot.play d (Slot.take i s).1
/-- Type bit from the common line flag. -/
def tag (s : Slot.Seed F) := Slot.bit d s.1.1.1
/-- Type bit from the common full or prefix flag. -/
def axis (s : Slot.Seed F) := Slot.bit d s.1.1.2
/-- Collect the two pilot classes, both type bits and all three rank flags. -/
def stamp (s : Slot.Seed F) : Stamp :=
  (((kind (mode d false s),kind (mode d true s)),tag d s,axis d s),
    ranks (Slot.raw s.2.1) (Slot.raw s.2.2))

/-- Read the local mode class of a specified player. -/
def own (z : Stamp) := if i then z.1.1.2 else z.1.1.1
/-- Determine whether to retain the comparison under the rank rules. -/
def live (z : Stamp) : Bool :=
  match z.1.1.1,z.1.1.2 with
  | .line,.line => z.2.1
  | .line,.full => z.2.2.1
  | .full,.line => z.2.2.2
  | _,_ => true

/-- Require the control lookups used to select the physical comparison. -/
def Active (a : Bank F X) (d : Control F) (s : X → Slot.Seed F) :=
  (∀ j, Lookup a (fun x => mode d j (s x))) ∧ Lookup a (fun x => stamp d (s x))

omit [Fintype F] [CharP F 2] in
/-- The control data recover the player's mode class. -/
lemma owns (s : Slot.Seed F) : own i (stamp d s) = kind (mode d i s) := by
  cases i <;> rfl

omit [Fintype F] [CharP F 2] in
/-- The retention bit agrees exactly with the slot's rank condition. -/
lemma live_iff (s : Slot.Seed F) : live (stamp d s) = true ↔ Slot.keep d s := by
  simp only [live,stamp,mode,Slot.take,Bool.false_eq_true,if_false,if_true,Slot.keep]
  cases Slot.play d s.2.1.1 <;> cases Slot.play d s.2.2.1 <;>
    simp [kind,Slot.includePair,ranks]

end

/-! Reusable control bits from 596 further ANDs (sec:packing). -/
section

omit [Fintype F] [CharP F 2] in
/-- Existing control lookups survive enlargement. -/
lemma Active.mono (h : Active a d s) (l : a ≤ b) : Active b d s :=
  ⟨fun i => (h.1 i).mono l,h.2.mono l⟩

omit [Fintype F] [CharP F 2] in
/-- Read the combination of a pilot class and line flag. -/
lemma Active.line (h : Active a d s) :
    Lookup a (fun x => (kind (mode d i (s x)),tag d (s x))) :=
  (h.2.map (fun z => (own i z,z.1.2.1))).congr fun x =>
    Prod.ext (owns d i (s x)) rfl

include r in
omit [Fintype F] in
/-- Combine pilot, type and rank information using 596 binary products. -/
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

/-! Linear observations of the reordered slot (sec:packing). -/

omit [Fintype F] [CharP F 2] in
/-- Recover all linear observations of the protocol seed. -/
lemma seed_view {v : X → Vault F} (h : View a v) : View a (fun x => seed (v x)) := by
  have y := h.snd.fst
  have z := h.snd.snd
  exact (y.fst.pair z.fst).pair ((h.fst.fst.pair
    (y.snd.fst.pair z.snd.fst.fst)).pair (h.fst.snd.pair (y.snd.snd.pair z.snd.fst.snd)))

omit [Fintype F] [CharP F 2] in
/-- Access the chosen player's private coordinates. -/
lemma private_view (h : View a s) : View a (fun x => Slot.take i (s x)) := by
  cases i
  · exact h.snd.fst
  · exact h.snd.snd

include r in
/-- Produce one local slot question from the seed and available controls. -/
lemma sampler (h : View a s) (k : Active a d s) :
    Can a (1029*4) (fun b => View b (fun x => Slot.ask d i (s x))) :=
  visit r d (k.1 i) (k.line d i) h.fst (private_view i h)

end MIPStar.GapFormal.ScalePrice.Wiring
