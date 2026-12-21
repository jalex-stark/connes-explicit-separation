import Connes.FiniteRules
import Connes.BinaryScore.Interface

/-! ECHO §1. The ordinary tests pick out one failing rule whenever
a supported pair is lost. Diagonal questions test one event at a time. -/
namespace MIPStar.Connes.Echo

variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Fintype I] {n m a : ℕ}

abbrev Entry (n m a : ℕ) := Rule a 2 (Fin n) (Fin m)
abbrev sheet (L : List (Entry n m a)) := Rule.spec (Equiv.refl _) (Equiv.refl _) L

theorem failure (L : List (Entry n m a)) (x : Fin n) (y : Fin m) (u : Fin a) (v : Fin 2)
    (p : (sheet L).played.w x y ≠ 0) (t : (sheet L).played.V x y u v = false) :
    ∃ r ∈ L, r.x = x ∧ r.y = y ∧ r.accept u v = false := by
  have d := ((sheet L).present x y).mp
    (lt_of_le_of_ne ((sheet L).played.w_nonneg x y) (Ne.symm p))
  apply Rule.some_failure (Equiv.refl _) (Equiv.refl _)
  apply Bool.eq_false_iff.mpr
  intro h
  exact Bool.false_ne_true (t.symm.trans (((sheet L).win x y u v).mpr ⟨d,h⟩))

#print axioms failure
end MIPStar.Connes.Echo
