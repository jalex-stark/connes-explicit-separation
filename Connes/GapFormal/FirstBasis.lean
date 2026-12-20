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


/-- Binary scalar field of the first encoding (sec:intermediate). -/
abbrev Bit := ZMod 2
/-- Binary basis indexed by the eighteen coordinates (sec:intermediate). -/
abbrev Frame (F : Type) [Field F] [Algebra Bit F] := Module.Basis (Fin 18) Bit F

omit [CharP F 2] in
/-- An input field of the specified size has binary dimension eighteen (sec:intermediate). -/
lemma dimension (q : Fintype.card F = 2^18) : Module.finrank Bit F = 18 := by
  have h := Fintype.card_congr (Module.finBasis Bit F).equivFun.toEquiv
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card,q] at h
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) h.symm

/-- Choose a basis of the required cardinality (sec:intermediate). -/
def frame (q : Fintype.card F = 2^18) : Frame F :=
  Module.finBasisOfFinrankEq Bit F (dimension q)

/-- Indexed iterates of the binary Frobenius (sec:intermediate). -/
def frob (F : Type) [Field F] [CharP F 2] (i : Fin 18) := iterateFrobenius F 2 i.val

/-- Every binary scalar is zero or one (sec:intermediate). -/
lemma binary (b : Bit) : b = 0 ∨ b = 1 := by revert b; decide

omit [Fintype F] [Algebra (ZMod 2) F] in
/-- An element added to itself vanishes in characteristic two (sec:intermediate). -/
lemma cancel (x : F) : x+x = 0 := by
  have h : (2:F) = 0 := by simpa using CharP.cast_eq_zero F 2
  rw [← two_mul,h,zero_mul]

omit [Fintype F] in
/-- Binary scalars are fixed by iterated Frobenius (sec:intermediate). -/
lemma raised (b : Bit) (i : Fin 18) : frob F i (↑₂ b) = ↑₂ b := by
  rcases binary b with h|h <;> simp only [h,map_zero,map_one]

variable (e : Frame F)
omit [CharP F 2] in
/-- Express a basis coordinate using the trace dual (sec:intermediate). -/
lemma dual (x : F) (j : Fin 18) :
    e.equivFun x j = Algebra.trace Bit F (x*e.traceDual j) := by
  rw [Module.Basis.equivFun_apply,← Algebra.traceForm_apply,
    ← Module.Basis.traceDual_repr_apply,Module.Basis.traceDual_traceDual]

/-- Expand a binary coordinate into Frobenius conjugates (sec:intermediate). -/
theorem projection_formula (q : Fintype.card F = 2^18) (x : F) (j : Fin 18) :
    ↑₂ (e.equivFun x j) = ∑ t : Fin 18, frob F t (e.traceDual j)*frob F t x := by
  rw [dual,FiniteField.algebraMap_trace_eq_sum_pow,Nat.card_eq_fintype_card,ZMod.card,
    dimension q,Finset.sum_range]
  simp only [frob,iterateFrobenius_def,mul_pow,mul_comm]

#print axioms frame
#print axioms projection_formula
end MIPStar.GapFormal.ScalePrice.First
