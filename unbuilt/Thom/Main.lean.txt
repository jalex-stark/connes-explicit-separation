import scratch.connes.Thom.Universal
import scratch.connes.Compress.Final
import scratch.connes.SlotMetric

/-! NORMALIZATION.md §3 and SEVEN.md §1. The metric product hypotheses of
FromMetric and SlotMetric, with their original quantifiers. -/
namespace MIPStar.Connes.Thom

open Filter

/-- The 24-root, 30-generator certificate applied to the metric quotient. -/
theorem matrix_normalization (ω : Ultrafilter ℕ) (hω : (ω : Filter ℕ) ≤ atTop) :
    ConnesMetric.MatrixNormalization ω := by
  intro d hd x s b hp hb
  letI : ∀ n, NeZero (d n) := hd
  obtain ⟨H,T,c⟩ := Compress.rel_certificate hp hb
  exact marked ω hω c

/-- The five-root, nine-generator certificate for the smaller presentation. -/
theorem rigidity (ω : Ultrafilter ℕ) (hω : (ω : Filter ℕ) ≤ atTop) :
    ConnesThirty.Rigidity ω := by
  intro d hd a b c r t y hp
  letI : ∀ n, NeZero (d n) := hd
  obtain ⟨H,T,hc⟩ := Compress.seven_certificate hp
  rw [ConnesSeven.formula]
  exact marked ω hω hc

#print axioms matrix_normalization
#print axioms rigidity

end MIPStar.Connes.Thom
