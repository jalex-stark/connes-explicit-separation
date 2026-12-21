import Connes.GapFormal.PadDecoder
import Connes.GapFormal.QuadFirst
import Mathlib.FieldTheory.Finite.Trace

/-! costfirst.tex sec:intermediate. A binary basis with explicit dual coordinates. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First
open Signal (Draw)
open Wire Finset SumTest Power
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
local notation "Par" => (Draw.uniform F)
local notation "↑₂" => (algebraMap (ZMod 2) F)

section

/-- Binary scalar field of the first encoding. -/
abbrev Bit := ZMod 2
/-- Binary basis indexed by the eighteen coordinates. -/
abbrev Frame (F : Type) [Field F] [Algebra Bit F] := Module.Basis (Fin 18) Bit F

omit [CharP F 2] in
/-- An input field of the specified size has binary dimension eighteen. -/
lemma dimension (q : Fintype.card F = 2^18) : Module.finrank Bit F = 18 := by
  have h := Fintype.card_congr (Module.finBasis Bit F).equivFun.toEquiv
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card,q] at h
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) h.symm

/-- Choose a basis of the required cardinality. -/
def frame (q : Fintype.card F = 2^18) : Frame F :=
  Module.finBasisOfFinrankEq Bit F (dimension q)

/-- Indexed iterates of the binary Frobenius. -/
def frob (F : Type) [Field F] [CharP F 2] (i : Fin 18) := iterateFrobenius F 2 i.val

/-- Every binary scalar is zero or one. -/
lemma binary (b : Bit) : b = 0 ∨ b = 1 := by revert b; decide

omit [Fintype F] [Algebra (ZMod 2) F] in
/-- An element added to itself vanishes in characteristic two. -/
lemma cancel (x : F) : x+x = 0 := by
  have h : (2:F) = 0 := by simpa using CharP.cast_eq_zero F 2
  rw [← two_mul,h,zero_mul]

omit [Fintype F] in
/-- Binary scalars are fixed by iterated Frobenius. -/
lemma raised (b : Bit) (i : Fin 18) : frob F i (↑₂ b) = ↑₂ b := by
  rcases binary b with h|h <;> simp only [h,map_zero,map_one]

variable (e : Frame F)
omit [CharP F 2] in
/-- Express a basis coordinate using the trace dual. -/
lemma dual (x : F) (j : Fin 18) :
    e.equivFun x j = Algebra.trace Bit F (x*e.traceDual j) := by
  rw [Module.Basis.equivFun_apply,← Algebra.traceForm_apply,
    ← Module.Basis.traceDual_repr_apply,Module.Basis.traceDual_traceDual]

/-- Expand a binary coordinate into Frobenius conjugates. -/
theorem projection_formula (q : Fintype.card F = 2^18) (x : F) (j : Fin 18) :
    ↑₂ (e.equivFun x j) = ∑ t : Fin 18, frob F t (e.traceDual j)*frob F t x := by
  rw [dual,FiniteField.algebraMap_trace_eq_sum_pow,Nat.card_eq_fintype_card,ZMod.card,
    dimension q,Finset.sum_range]
  simp only [frob,iterateFrobenius_def,mul_pow,mul_comm]

end

/-! Four legal symbols and degree-two coordinate tests. -/
section

/-- The binary coordinate pair represented by x has second entry x²+x. -/
structure Root (F : Type) [Field F] where
  val : F
  relation : val^2 + val = 1

omit [CharP F 2] [Algebra (ZMod 2) F] in
/-- Find a nonidentity cube root of one in the chosen field. -/
lemma primitive (q : Fintype.card F = 2^18) : ∃ a : F, a ≠ 1 ∧ a^3 = 1 := by
  have d : 3 ∣ Fintype.card Fˣ := by rw [Fintype.card_units,q]; decide
  obtain ⟨u,h⟩ := exists_prime_orderOf_dvd_card 3 d
  refine ⟨u,fun k => ?_,?_⟩
  · have r : u = 1 := Units.ext k
    rw [r,orderOf_one] at h
    contradiction
  · have l := pow_orderOf_eq_one u
    rw [h] at l
    simpa using congrArg (fun a : Fˣ => (a:F)) l

omit [Algebra (ZMod 2) F] in
/-- Construct the cube root data for the symbol encoding. -/
theorem root (q : Fintype.card F = 2^18) : Nonempty (Root F) := by
  obtain ⟨x,k,h⟩ := primitive q
  have a : x^2+x+1 = 0 := by
    apply (mul_eq_zero.mp (show (x-1)*(x^2+x+1) = 0 from by
      linear_combination h)).resolve_left (sub_ne_zero.mpr k)
  exact ⟨x,add_right_cancel (a.trans (cancel 1).symm)⟩

/-- Pair of binary digits carried by one symbol. -/
abbrev Digit := Fin 2 → Bit

/-- Identify the four symbols with pairs of bits. -/
def code : Fin 4 ≃ Digit := Fintype.equivOfCardEq (by
  simp only [Digit,Bit,Fintype.card_fun,Fintype.card_fin,ZMod.card]
  decide)

namespace Root
variable (r : Root F)
omit [Fintype F]

/-- Encode two bits using the chosen cube root. -/
def pack (a : Digit) := ↑₂ (a 0) + r.val*↑₂ (a 1)
/-- Quadratic extractor for the second bit. -/
def low (x : F) := x^2+x
/-- Quadratic extractor for the first bit. -/
def high (x : F) := x+r.val*low x

omit [CharP F 2] in
/-- Symbol packing preserves addition. -/
lemma pack_add (a b : Digit) : r.pack (a+b) = r.pack a+r.pack b := by
  simp only [pack,Pi.add_apply,map_add]
  ring

/-- The second bit is recovered by the first extractor. -/
lemma pack_low (a : Digit) : low (r.pack a) = ↑₂ (a 1) := by
  have sq (i) : (↑₂ (a i))^2 = ↑₂ (a i) := by
    rcases binary (a i) with h|h <;> simp [h]
  simp only [low,pack,add_sq,mul_pow,sq]
  have h : (2:F) = 0 := by simpa using CharP.cast_eq_zero F 2
  linear_combination ↑₂ (a 1) * r.relation + ↑₂ (a 0) * (1+r.val*↑₂ (a 1)) * h

/-- The first bit is recovered by the other extractor. -/
lemma pack_high (a : Digit) : r.high (r.pack a) = ↑₂ (a 0) := by
  rw [high,pack_low,pack,add_assoc,cancel,add_zero]

/-- Packing the two bits is injective. -/
lemma injective : Function.Injective r.pack := by
  intro x y e
  funext i
  apply (algebraMap Bit F).injective
  fin_cases i
  · exact (r.pack_high x).symm.trans ((congrArg r.high e).trans (r.pack_high y))
  · exact (r.pack_low x).symm.trans ((congrArg low e).trans (r.pack_low y))

/-- Embed the four legal symbols into the field. -/
def sym : Fin 4 ↪ F := code.toEmbedding.trans ⟨r.pack,r.injective⟩

end Root

end

/-! costfirst.tex. Cubic selectors and the four-root legality test (sec:intermediate). -/
section

/-- Polynomial vanishing on the four legal symbols. -/
def phi (x : F) := x^4+x

omit [Fintype F] [CharP F 2] in
/-- Squaring fixes an embedded bit. -/
lemma from_bit (a : Bit) : (↑₂ a)^2 = ↑₂ a := by
  rcases binary a with h|h <;> simp [h]

omit [Algebra (ZMod 2) F] [Fintype F] in
/-- Composing the second-bit extractor with itself gives the legality polynomial. -/
lemma low_low (x : F) : Root.low (Root.low x) = phi x := by
  have h : (2:F) = 0 := by simpa using CharP.cast_eq_zero F 2
  unfold Root.low phi
  linear_combination (x^3+x^2)*h

omit [Fintype F] in
/-- Every element fixed by squaring is an embedded bit. -/
lemma is_bit {x : F} (h : Root.low x = 0) : ∃ a : Bit, ↑₂ a = x := by
  rw [show Root.low x = x*(x+1) by unfold Root.low; ring] at h
  rcases mul_eq_zero.mp h with k|k
  · exact ⟨0,by rw [k,map_zero]⟩
  exact ⟨1,by rw [map_one]; exact add_right_cancel ((cancel _).trans k.symm)⟩

namespace Root
variable (r : Root F)
omit [Fintype F]

/-- Express a symbol by packing its binary coordinates. -/
lemma sym_pack (a : Fin 4) : r.sym a = r.pack (code a) := rfl

/-- All packed symbols are roots of the legality polynomial. -/
lemma vanishes (a : Digit) : phi (r.pack a) = 0 := by
  rw [← low_low,pack_low,low,from_bit,cancel]

/-- The roots are precisely the embedded four symbols. -/
lemma legal (x : F) : phi x = 0 ↔ ∃ a, r.sym a = x := by
  constructor
  · intro h
    have u : low (low x) = 0 := (low_low x).trans h
    obtain ⟨b,k⟩ := is_bit u
    have i : low (r.high x) = 0 := by
      have s : (2:F) = 0 := by simpa using CharP.cast_eq_zero F 2
      unfold high
      rw [← k,low,add_sq,mul_pow,from_bit]
      change _ = 0
      have j : x^2+x = ↑₂ b := k.symm
      linear_combination j + ↑₂ b * r.relation +
        (x*(r.val*↑₂ b)+↑₂ b)*s
    obtain ⟨a,e⟩ := is_bit i
    refine ⟨code.symm ![a,b],?_⟩
    rw [sym_pack,Equiv.apply_symm_apply,pack]
    change ↑₂ a + r.val*↑₂ b = x
    rw [e,k,high,add_assoc,cancel,add_zero]
  · rintro ⟨a,rfl⟩
    exact r.vanishes _

/-- Use the cube of the difference to select equality of two legal symbols. -/
lemma select (a b : Fin 4) : 1+(r.sym a+r.sym b)^3 = if a = b then 1 else 0 := by
  by_cases k : a = b
  · rw [if_pos k,k,cancel]; norm_num
  rw [if_neg k]
  have h : r.sym a+r.sym b ≠ 0 := by
    intro h
    exact k (r.sym.injective (add_right_cancel (h.trans (cancel _).symm)))
  apply (mul_eq_zero.mp (show (r.sym a+r.sym b)*(1+(r.sym a+r.sym b)^3) = 0 from ?_)).resolve_left h
  rw [show ∀ x : F, x*(1+x^3) = phi x by intro x; unfold phi; ring]
  rw [sym_pack,sym_pack,← pack_add,vanishes]

end Root

end

/-! Group the bits of each position into nine pairs (sec:intermediate). -/

/-- Array of 153 four-valued cells. -/
abbrev Cells := Fin 153 → Fin 4
/-- The seventeen position coordinates including the final scalar. -/
abbrev Axis := Option (Fin 16)

/-- Allocate nine cells to each coordinate. -/
def slot : Axis × Fin 9 ≃ Fin 153 := Fintype.equivOfCardEq (by
  simp only [Axis,Fintype.card_prod,Fintype.card_option,Fintype.card_fin])

/-- Group the eighteen bits into nine pairs. -/
def part : Fin 18 ≃ Fin 9 × Fin 2 := Fintype.equivOfCardEq (by
  simp only [Fintype.card_prod,Fintype.card_fin])

variable (r : Root F) (e : Frame F)
local notation "Pts" => (Draw.uniform (Wide.V F))

/-- Embed the full array into the raw point space. -/
def grid (x : Cells) : Wide.V F := fun i => r.sym (x i)
/-- Read the bits for a single position coordinate. -/
def bits (x : Cells) (i : Axis) (j : Fin 18) :=
  code (x (slot (i,(part j).1))) (part j).2
/-- Assemble the field value of a coordinate from its bits. -/
def fieldAt (x : Cells) (i : Axis) := e.equivFun.symm (bits x i)
/-- Interpret the cell array as an evaluation position. -/
def position (x : Cells) : Seed.Domain F := (fun i => fieldAt e x (some i),fieldAt e x none)
/-- Encode a position as an array of paired bits. -/
def cellOf (s : Seed.Domain F) : Cells := fun i =>
  code.symm (fun b => e.equivFun (coords s (slot.symm i).1) (part.symm ((slot.symm i).2,b)))

section
omit [Fintype F] [CharP F 2]

/-- Read a coordinate of the decoded position. -/
lemma coord (x : Cells) (i : Axis) : coords (position e x) i = fieldAt e x i := by
  cases i <;> rfl

/-- Re-encoding a position preserves its basis coordinates. -/
lemma recover_bits (s : Seed.Domain F) (i : Axis) :
    bits (cellOf e s) i = e.equivFun (coords s i) := by
  funext j
  simp only [bits,cellOf,Equiv.apply_symm_apply,Equiv.symm_apply_apply,Prod.mk.eta]

/-- Decoding the cell array recovers the original position. -/
lemma recover_position (s : Seed.Domain F) : position e (cellOf e s) = s := by
  have h (i : Axis) : fieldAt e (cellOf e s) i = coords s i := by
    rw [fieldAt,recover_bits,LinearEquiv.symm_apply_apply]
  simp only [position,h,coords]

end

omit [Fintype F] in
/-- Expand a Frobenius conjugate of a position coordinate in the binary basis. -/
lemma raised_coord (x : Cells) (i : Axis) (t : Fin 18) :
    frob F t (coords (position e x) i) = ∑ j, frob F t (e j)*↑₂ (bits x i j) := by
  rw [coord,fieldAt,Module.Basis.equivFun_symm_apply,map_sum]
  exact sum_congr rfl fun j _ => by rw [Algebra.smul_def,map_mul,raised,mul_comm]

end MIPStar.GapFormal.ScalePrice.First
