import Connes.TritAnswer
import Deprecated.Connes.TritGame

/-! Declarations formerly in `Connes.TritAnswer` that no main theorem uses. -/

/-! TRIT §2. Merge the unused fourth outcome into the null answer,
and collapse the last three answers into a single no. -/
namespace MIPStar.Connes.Trit

open Square Matrix

noncomputable section
variable {d k : ℕ}

variable (P : Obs d)

theorem reply_total : ∑ r, reply P r = 1 := by rw [Fin.sum_univ_two]; exact pick_sum _

end
end MIPStar.Connes.Trit
