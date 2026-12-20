import Connes.GapFormal.FirstBasis

/-! costfirst.tex sec:intermediate. Four legal symbols and degree-two coordinate tests. -/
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


/-- The binary coordinate pair represented by x has second entry x²+x (sec:intermediate). -/
structure Root (F : Type) [Field F] where
  val : F
  relation : val^2 + val = 1

omit [CharP F 2] [Algebra (ZMod 2) F] in
/-- Find a nonidentity cube root of one in the chosen field (sec:intermediate). -/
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
/-- Construct the cube root data for the symbol encoding (sec:intermediate). -/
theorem root (q : Fintype.card F = 2^18) : Nonempty (Root F) := by
  obtain ⟨x,k,h⟩ := primitive q
  have a : x^2+x+1 = 0 := by
    apply (mul_eq_zero.mp (show (x-1)*(x^2+x+1) = 0 from by
      linear_combination h)).resolve_left (sub_ne_zero.mpr k)
  exact ⟨x,add_right_cancel (a.trans (cancel 1).symm)⟩

/-- Pair of binary digits carried by one symbol (sec:intermediate). -/
abbrev Digit := Fin 2 → Bit

/-- Identify the four symbols with pairs of bits (sec:intermediate). -/
def code : Fin 4 ≃ Digit := Fintype.equivOfCardEq (by
  simp only [Digit,Bit,Fintype.card_fun,Fintype.card_fin,ZMod.card]
  decide)

namespace Root
variable (r : Root F)
omit [Fintype F]

/-- Encode two bits using the chosen cube root (sec:intermediate). -/
def pack (a : Digit) := ↑₂ (a 0) + r.val*↑₂ (a 1)
/-- Quadratic extractor for the second bit (sec:intermediate). -/
def low (x : F) := x^2+x
/-- Quadratic extractor for the first bit (sec:intermediate). -/
def high (x : F) := x+r.val*low x

omit [CharP F 2] in
/-- Symbol packing preserves addition (sec:intermediate). -/
lemma pack_add (a b : Digit) : r.pack (a+b) = r.pack a+r.pack b := by
  simp only [pack,Pi.add_apply,map_add]
  ring

/-- The second bit is recovered by the first extractor (sec:intermediate). -/
lemma pack_low (a : Digit) : low (r.pack a) = ↑₂ (a 1) := by
  have sq (i) : (↑₂ (a i))^2 = ↑₂ (a i) := by
    rcases binary (a i) with h|h <;> simp [h]
  simp only [low,pack,add_sq,mul_pow,sq]
  have h : (2:F) = 0 := by simpa using CharP.cast_eq_zero F 2
  linear_combination ↑₂ (a 1) * r.relation + ↑₂ (a 0) * (1+r.val*↑₂ (a 1)) * h

/-- The first bit is recovered by the other extractor (sec:intermediate). -/
lemma pack_high (a : Digit) : r.high (r.pack a) = ↑₂ (a 0) := by
  rw [high,pack_low,pack,add_assoc,cancel,add_zero]

/-- Packing the two bits is injective (sec:intermediate). -/
lemma injective : Function.Injective r.pack := by
  intro x y e
  funext i
  apply (algebraMap Bit F).injective
  fin_cases i
  · exact (r.pack_high x).symm.trans ((congrArg r.high e).trans (r.pack_high y))
  · exact (r.pack_low x).symm.trans ((congrArg low e).trans (r.pack_low y))

/-- Embed the four legal symbols into the field (sec:intermediate). -/
def sym : Fin 4 ↪ F := code.toEmbedding.trans ⟨r.pack,r.injective⟩

#print axioms root
#print axioms sym
end Root
end MIPStar.GapFormal.ScalePrice.First
