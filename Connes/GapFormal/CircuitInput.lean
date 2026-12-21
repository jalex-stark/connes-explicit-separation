import Connes.GapFormal.CircuitMul

/-! costpacked.tex. Cubic interpolation of the product of two bits (sec:packed). -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Circuit
open Finset Lists
open SumTest (Record Cubic)
open Feed (Width)
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {F X Y I J : Type} [Field F]

section
variable {a b c : Bank F X} {f g : X → F}

section
variable [CharP F 2] (r : First.Root F)
open First (Root cancel)

/-- The quadratic extractor returns the second bit of a packed pair. -/
lemma second_bit (x y : F) (a : x^2=x) (b : y^2=y) :
    Root.low (x+r.val*y) = y := by
  rw [Root.low,add_sq,mul_pow,a,b]
  have h : (2:F) = 0 := by simpa using CharP.cast_eq_zero F 2
  linear_combination y * r.relation + x*r.val*y*h + cancel x

/-- Two extractor equations characterize the required packed value. -/
lemma two_bits (x y z : F) (a : x^2=x) (b : y^2=y) :
    r.high z = x ∧ Root.low z = y ↔ z = x+r.val*y := by
  constructor
  · rintro ⟨h,k⟩
    rw [← h,← k,Root.high,add_assoc,cancel,add_zero]
  · rintro rfl
    exact ⟨by rw [Root.high,second_bit r x y a b,add_assoc,cancel,add_zero],
      second_bit r x y a b⟩

/-- Express the product of the bits using the packed value and its powers. -/
lemma output (x y : F) (a : x^2=x) (b : y^2=y) :
    (x+r.val*y)^3 + (x+r.val*y)^2 - r.val*y = x*y := by
  have h := second_bit r x y a b
  unfold Root.low at h
  linear_combination (x+r.val*y)*h + r.val*b

/-! Two equations, one cell and no quartic cost for AND (sec:packed). -/

omit [CharP F 2] in
/-- The second-bit extractor uses only unary cubic terms. -/
lemma low : Unary (Root.low (F:=F)) :=
  fun i => (Formula.power i 2).add (Formula.entry i)

omit [CharP F 2] in
/-- The first-bit extractor uses only unary cubic terms. -/
lemma high : Unary r.high :=
  fun i => (Formula.entry i).add ((low i).scale r.val)

include r in
/-- With idempotent inputs the two equations already force the legal symbol. -/
lemma Seen.bitMul (h : Seen a f) (k : Seen a g)
    (e : ∀ x, f x ^ 2 = f x) (l : ∀ x, g x ^ 2 = g x) :
    Can a 1 (fun b => Seen b (fun x => f x * g x)) := by
  refine (gate h k (high r) low (fun x => f x + r.val * g x)
    (fun x z => two_bits r _ _ z (e x) (l x))).map ?_
  intro b hb s
  exact ((s.cube.add s.sq).sub ((k.mono hb).scale r.val)).congr
    (fun x => output r _ _ (e x) (l x))

end

/-! costcircuit.tex. Split each pattern into two with one product (sec:packing). -/
variable [CharP F 2] [Fintype F] (r : First.Root F)
open First (Bit pattern)
open Feed (Bits)

variable {n : ℕ}

section

omit [Fintype F] [CharP F 2] in
/-- Factor a pattern selector into its leading bit selector and a suffix. -/
lemma pattern_cons (u : Bits (n+1)) (y : Fin (n+1) → F) :
    pattern u y = First.gate (u 0) (y 0) * pattern (Fin.tail u) (Fin.tail y) := by
  rw [pattern,Fin.prod_univ_succ]
  rfl

omit [Fintype F] [CharP F 2] in
/-- Compute either linear bit selector from the given field expression. -/
lemma Seen.gate (h : Seen a f) (i : Bit) : Seen a (fun x => First.gate i (f x)) := by
  by_cases k : i = 0
  · simp only [First.gate,k,if_true]
    exact (const _).add h
  simpa only [First.gate,if_neg k] using h

omit [Fintype F] in
/-- A pattern on binary inputs is itself binary. -/
lemma bit_pattern (u : Bits n) (y : Fin n → F) (e : ∀ i, y i ^ 2 = y i) :
    pattern u y ^ 2 = pattern u y := by
  rw [pattern,← prod_pow]
  refine prod_congr rfl fun i _ => ?_
  unfold First.gate
  split
  · rw [add_sq,e,one_pow,show (2:F) = 0 by simpa using CharP.cast_eq_zero F 2]
    ring
  exact e i

omit [Fintype F] [CharP F 2] in
/-- Compute both child selectors using one product and a subtraction. -/
lemma Seen.children (h : Seen a g) (k : Seen a (fun x => f x * g x)) (t : Bit) :
    Seen a (fun x => First.gate t (f x) * g x) := by
  by_cases e : t = 0
  · simp only [First.gate,e,if_true,add_mul,one_mul]
    exact h.add k
  simpa only [First.gate,if_neg e] using k

end

/-! All suffixes can share their indicators at the next level (sec:packing). -/
section

/-- Require all bit-pattern selectors to be available as field expressions. -/
def Patterns (a : Bank F X) (z : X → Fin n → F) :=
  ∀ u, Seen a (fun x => pattern u (z x))

/-- Use four cells for general products or one for binary products. -/
def Rate (p : ℕ) (z : X → Fin n → F) := p = 4 ∨ (p = 1 ∧ ∀ x i, z x i ^ 2 = z x i)

omit [Fintype F] [CharP F 2] in
/-- The same product cost applies to every suffix. -/
lemma Rate.tail {p : ℕ} {z : X → Fin (n+1) → F} (h : Rate p z) :
    Rate p (fun x => Fin.tail (z x)) :=
  h.imp id (fun k => ⟨k.1,fun x i => k.2 x i.succ⟩)

variable {z : X → Fin (n+1) → F} {p : ℕ}

include r in
/-- Extend each suffix selector to both children with one multiplication. -/
lemma expand (e : Rate p z) (h : Seen a (fun x => z x 0))
    (k : Patterns a (fun x => Fin.tail (z x))) :
    Can a (Fintype.card (Bits n) * p) (fun b => Patterns b z) := by
  let part (u : Bits n) (x : X) := pattern u (Fin.tail (z x))
  have g (u : Bits n) : Can a p (fun b => Seen b (fun x => z x 0 * part u x)) := by
    rcases e with rfl|⟨rfl,d⟩
    · exact h.mul r (k u)
    · exact h.bitMul r (k u) (fun x => d x 0)
        (fun x => bit_pattern _ _ fun i => d x i.succ)
  refine (Can.each (R:=fun u b => Seen b (fun x => z x 0 * part u x)) g).map ?_
  intro b hb w u
  simp only [pattern_cons u]
  exact ((k (Fin.tail u)).mono hb).children (w (Fin.tail u)) _

end

/-! At most 2^n - 2 multiplications for all n-bit patterns (sec:packing). -/

/-- Count length n binary words. -/
lemma card_bits (n : ℕ) : Fintype.card (Bits n) = 2^n := by
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]

/-- Add one level of binary indicators to the pattern count. -/
private lemma count (n p : ℕ) :
    (2^(n+1)-2)*p + Fintype.card (Bits (n+1)) * p = (2^(n+2)-2)*p := by
  rw [card_bits,← add_mul]
  congr 1
  have : 0 < 2^n := by positivity
  rw [pow_succ 2 (n+1),pow_succ 2 n]
  omega

include r in
/-- Compute all pattern selectors with the shared suffix construction. -/
theorem patterns {p : ℕ} {z : X → Fin (n+1) → F} (e : Rate p z)
    (h : ∀ i, Seen a (fun x => z x i)) :
    Can a ((2^(n+1)-2)*p) (fun b => Patterns b z) := by
  induction n with
  | zero =>
    rw [show (2^(0+1)-2)*p = 0 by simp]
    refine Can.pure fun b l u => ?_
    exact (((h 0).mono l).gate (u 0)).congr fun x =>
      (Fin.prod_univ_one (fun i => First.gate (u i) (z x i))).symm
  | succ n ih =>
    rw [← count n p]
    exact (ih e.tail (fun i => h i.succ)).seq fun b k w =>
      expand r e ((h 0).mono k) w

end

/-! All control functions of a known tuple of bits (sec:packing). -/
section

/-- Free access to any field-valued table indexed by this signal. -/
def Lookup (a : Bank F X) (u : X → I) := ∀ p : I → F, Seen a (fun x => p (u x))

namespace Lookup
variable {a b c : Bank F X} {f g : X → F}
variable {u : X → I} {v : X → J}

/-- Preserve lookup access after enlarging the bank. -/
lemma mono (h : Lookup a u) (k : a ≤ b) : Lookup b u :=
  fun p => (h p).mono k

/-- Postprocess an available lookup by any fixed function. -/
lemma map (h : Lookup a u) (p : I → J) : Lookup a (fun x => p (u x)) :=
  fun g => h (g ∘ p)

/-- Transfer lookup access by pointwise equality. -/
lemma congr (h : Lookup a u) {w : X → I} (k : ∀ x, u x = w x) : Lookup a w :=
  funext k ▸ h

/-- Constant lookup values need no additional cells. -/
lemma const (i : I) : Lookup a (fun _ => i) := fun _ => Seen.const _

/-- Construct a lookup from the individual equality indicators. -/
lemma indicators [Fintype I] [DecidableEq I]
    (h : ∀ i, Seen a (fun x => if i = u x then 1 else 0)) : Lookup a u := by
  intro p
  refine (Seen.sum (u:=fun i x => p i * (if i = u x then 1 else 0))
    (fun i => (h i).scale (p i))).congr ?_
  intro x
  simp

/-- Use one binary indicator to provide arbitrary Boolean lookups. -/
lemma bool {w : X → Bool} (h : Seen a (fun x => if w x then 1 else 0)) : Lookup a w := by
  intro p
  refine ((Seen.const (p false)).add (h.scale (p true - p false))).congr ?_
  intro x
  cases w x <;> simp

end Lookup

end

/-! Combining previously indexed classes with one AND per joint class. -/
section
variable {a b c : Bank F X} {f g : X → F}

section
variable {u : X → I} {v : X → J}
variable [Fintype I] [Fintype J] [CharP F 2] (r : First.Root F)

include r in
/-- Multiply the two class indicators for each joint lookup value (sec:packing). -/
lemma Lookup.pair (h : Lookup a u) (k : Lookup a v) :
    Can a (Fintype.card I * Fintype.card J) (fun b => Lookup b (fun x => (u x,v x))) := by
  let t (p : I × J) (x : X) : F := if p = (u x,v x) then 1 else 0
  have step (p : I × J) : Can a 1 (fun b => Seen b (t p)) := by
    let l (i : I) : F := if p.1 = i then 1 else 0
    let d (j : J) : F := if p.2 = j then 1 else 0
    have g := (h l).bitMul r (k d) (by intro x; unfold l; split <;> simp)
      (by intro x; unfold d; split <;> simp)
    refine g.map fun _ _ w => w.congr fun x => ?_
    simp only [t,l,d,Prod.ext_iff]
    by_cases e : p.1 = u x <;> by_cases f : p.2 = v x <;> simp [e,f]
  have s := Can.each (R:=fun p b => Seen b (t p)) step
  rw [Fintype.card_prod,mul_one] at s
  exact s.map fun _ _ t => Lookup.indicators t

end

/-! Free Frobenius powers from individual field bits (sec:packing). -/
open First (Bit Frame Root binary)
open Feed (Bits)

variable [Algebra (ZMod 2) F] {e : Frame F}
local notation "↑₂" => (algebraMap (ZMod 2) F)

/-- Require access to every binary basis coordinate of a field expression. -/
def Unpacked (e : Frame F) (a : Bank F X) (f : X → F) :=
  ∀ i, Seen a (fun x => ↑₂ (e.equivFun (f x) i))

namespace Unpacked
/-- Binary coordinates remain accessible after enlargement. -/
lemma mono (h : Unpacked e a f) (l : a ≤ b) : Unpacked e b f :=
  fun i => (h i).mono l

/-- Evaluate a field endomorphism from the binary coordinates. -/
lemma raised (h : Unpacked e a f) (m : F →+* F) :
    Seen a (fun x => m (f x)) := by
  have k (b : Bit) : m (↑₂ b) = ↑₂ b := by
    rcases binary b with h|h <;> simp [h]
  refine (Seen.sum (u:=fun i x => m (e i) * ↑₂ (e.equivFun (f x) i))
    (fun i => (h i).scale _)).congr fun x => ?_
  conv_rhs => rw [← e.equivFun.symm_apply_apply (f x)]
  rw [Module.Basis.equivFun_symm_apply,map_sum]
  exact sum_congr rfl fun i _ => by rw [Algebra.smul_def,map_mul,k,mul_comm]

/-- Reconstruct the field expression from its binary coordinates. -/
lemma seen (h : Unpacked e a f) : Seen a f := h.raised (RingHom.id _)

end Unpacked

/-! Actual selectors from the 11-bit and 1-bit aliases (sec:packing). -/
variable [Fintype F] [CharP F 2] (r : Root F)
open First.Slot (Mode play bit)
open Feed (switches)

include r in
/-- Tabulate all patterns on a selected collection of basis bits. -/
lemma Unpacked.table (h : Unpacked e a f) {n : ℕ} (j : Fin (n+1) → Fin 18) :
    Can a (2^(n+1)-2) (fun b => Lookup b (fun x i => e.equivFun (f x) (j i))) := by
  let y (x : X) (i : Fin (n+1)) := e.equivFun (f x) (j i)
  let z (x : X) (i : Fin (n+1)) := ↑₂ (y x i)
  have k : Rate 1 z := by
    refine Or.inr ⟨rfl,fun x i => ?_⟩
    rcases binary (y x i) with t|t <;> simp [z,t]
  have u := patterns r k (a:=a) (fun i => h (j i))
  rw [mul_one] at u
  refine u.map fun b _ v => Lookup.indicators fun i => (v i).congr ?_
  intro x
  exact First.pattern_exact i (y x)

include r in
/-- Compute the pilot lookup with 2046 extra cells. -/
lemma Unpacked.pilot (h : Unpacked e a f) :
    Can a 2046 (fun b => Lookup b (fun x => play (switches e) (f x))) := by
  refine (h.table r (n:=10) (fun i => Feed.partitionBits 11 7 rfl (.inl i))).map ?_
  exact fun _ _ u => u.map (First.Slot.kind ∘ Feed.code11)

include r in
/-- Read the flag lookup without an extra cell. -/
lemma Unpacked.flag (h : Unpacked e a f) :
    Can a 0 (fun b => Lookup b (fun x => bit (switches e) (f x))) := by
  refine (h.table r (n:=0) (fun i => Feed.partitionBits 1 17 rfl (.inl i))).map ?_
  exact fun _ _ u => u.map Feed.code1

end

/-! Change of input variables and unrestricted field groups (sec:packing). -/

namespace Bank
variable (a : Bank F X) (f : Y → X)

/-- Reinterpret a bank along a change of input variables. -/
def pull : Bank F Y where
  I := a.I
  val y := a.val (f y)

omit [Field F] in
/-- Changing input variables preserves cell count. -/
lemma count_pull : (a.pull f).count = a.count := rfl

end Bank
variable {a b c : Bank F X} {f g : X → F}

/-- A surjective change of variables preserves legality. -/
lemma Legal.pull (h : Legal a) (p : Y → X) (k : Function.Surjective p) :
    Legal (a.pull p) := by
  obtain ⟨r,g⟩ := h
  refine ⟨r,fun z => (g z).trans ?_⟩
  constructor
  · rintro ⟨x,e⟩
    obtain ⟨y,rfl⟩ := k x
    exact ⟨y,e⟩
  · rintro ⟨y,e⟩
    exact ⟨p y,e⟩

/-- Pull a computed scalar back to the new input. -/
lemma Seen.pull (h : Seen a f) (p : Y → X) : Seen (a.pull p) (fun y => f (p y)) := by
  obtain ⟨r,g,k⟩ := h
  exact ⟨r,g,fun y => k (p y)⟩

/-- Pull vector observations back to the new input. -/
lemma View.pull {A : Type} [AddCommGroup A] [Module F A] {u : X → A} (h : View a u)
    (p : Y → X) : View (a.pull p) (fun y => u (p y)) :=
  fun l => (h l).pull p

/-- A legal storage scheme for an independent input of type X. -/
structure Input (F X : Type) [Field F] (n : ℕ) where
  bank : Bank F X
  legal : Legal bank
  count : bank.count ≤ n

namespace Input
variable {m n : ℕ} (l : Input F X n)

/-- Require a bank to contain the input layout of a specified value. -/
def Has (b : Bank F Y) (p : Y → X) := l.bank.pull p ≤ b

/-- Every layout is available from its own input bank. -/
lemma has : l.Has l.bank id := le_rfl

/-- Allocate unrestricted field coordinates as an input layout. -/
def free (I : Type) [Fintype I] : Input F (I → F) (Fintype.card I) where
  bank := ⟨I,id⟩
  legal := Legal.free Function.surjective_id
  count := le_rfl

end Input

end MIPStar.GapFormal.ScalePrice.Circuit
