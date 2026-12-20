import Connes.GapFormal.RecordResult
import Mathlib.Tactic.NormNum.Prime
import Mathlib.GroupTheory.OrderOfElement

/-! Dinur/paper/costreuse.tex, the 29-bit list. Use representatives
10^(6i), 0 ≤ i < 1986. Check their distinctness on the 22nd powers
of differences directly. These representatives merely reorder and
renormalize the same blocks. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Prism
open Wire Signal Finset
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-- Auxiliary residue field for the twelve-point block construction (sec:reuse). -/
abbrev P := ZMod 262153
/-- One of the twelve positions of a block (sec:reuse). -/
abbrev Slot := Fin 12
/-- Index of one of the 1,986 multiplicative shifts (sec:reuse). -/
abbrev Cycle := Fin 1986

/-- Verify primality of the auxiliary modulus (sec:reuse). -/
lemma prime : Nat.Prime 262153 := by norm_num
/-- Supply the primality proof for the residue field (sec:reuse). -/
scoped instance : Fact (Nat.Prime 262153) := ⟨prime⟩

/-- Residue of ten to the sixth power used to dilate the base block (sec:reuse). -/
def unit : P := 213541
/-- Image of the dilation multiplier under the twenty-second power (sec:reuse). -/
def turn : P := 65751

/-- One dilation acts on colors by the chosen multiplier (sec:reuse). -/
lemma relation : unit^22 = turn := by decide +kernel
/-- The color multiplier returns to one after 1,986 steps (sec:reuse). -/
lemma period : turn^1986 = 1 := by decide +kernel

/-- The only prime divisors of the candidate period are two, three and 331 (sec:reuse). -/
lemma divisors {p : ℕ} (hp : p.Prime) (e : p ∣ 1986) : p = 2 ∨ p = 3 ∨ p = 331 := by
  rw [show 1986 = 2*(3*331) by decide,hp.dvd_mul,hp.dvd_mul] at e
  rcases e with e|e|e
  · exact .inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp e)
  · exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp e))
  · exact .inr (.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp e))

/-- The color multiplier has exact order 1,986 (sec:reuse). -/
theorem order : orderOf turn = 1986 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by decide) period ?_
  intro p hp h
  rcases divisors hp h with rfl|rfl|rfl <;> decide +kernel

/-- Distinct cycle indices give distinct powers of the color multiplier (sec:reuse). -/
theorem different {i j : Cycle} (e : turn^i.val = turn^j.val) : i = j := by
  have h : IsOfFinOrder turn := isOfFinOrder_iff_pow_eq_one.mpr ⟨1986,by decide,period⟩
  have k := h.pow_inj_mod.mp e
  rw [order,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at k
  exact Fin.ext k

#print axioms prime
#print axioms order
#print axioms different
end MIPStar.GapFormal.ScalePrice.Prism
