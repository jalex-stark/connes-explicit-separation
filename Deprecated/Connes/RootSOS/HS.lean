import Connes.RootSOS.HS
import Deprecated.Connes.RootSOS.Interface
import Deprecated.Connes.RootSOS.Costs

/-! Declarations formerly in `Connes.RootSOS.HS` that no main theorem uses. -/

/-! KAZHDAN.md §2. The real part of the normalized Hilbert–Schmidt pairing.
The estimates even cover dimension zero, with the convention of Microstate.tr. -/

namespace MIPStar.Connes.RootSOS

open Microstate ConnesRound ConnesALT Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

variable {d : ℕ}

/-- Passage from the usual eighteen test laws to all thirty-six signed laws
costs a factor of at most three in unsquared distance. -/
theorem signed_of_unsigned {u : Fin 6 → unitary (M d)} {ε : ℝ}
    (he : 0 ≤ ε) (h : UnsignedLaws u ε) : SignedLaws u (3*ε) := by
  rw [UnsignedLaws, ← near_iff he] at h
  rw [SignedLaws, ← near_iff (show 0 ≤ 3*ε by positivity)]
  exact fun i => (uCost d).signed he (h i)

theorem hs_contraction (x : M d) (hx : ‖x‖ ≤ 1) : hs x ≤ 1 := by
  rcases isEmpty_or_nonempty (Fin d) with h | h
  · have e : x = 0 := Subsingleton.elim _ _
    simp [hs, q, e, tr_zero]
  · have ht := q_contract_left x hx 1
    have e : q (1 : M d) = 1 := by rw [q, conjTranspose_one, one_mul, tr_one]
    rw [mul_one, e] at ht
    rw [hs, Real.sqrt_le_iff, one_pow]
    exact ⟨by norm_num, ht⟩

end
end MIPStar.Connes.RootSOS
