import Connes.CrownGrid

/-! Declarations formerly in `Connes.CrownGrid` that no main theorem uses. -/

/-! FINITE2 §2. The regular Heisenberg array. For one family of lines use the
plain second-coordinate average. For the other change the last coordinate by ij. -/

namespace MIPStar.Connes.Crown.Grid

open Finset
noncomputable section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

omit [AddCommGroup E] [Module ℝ E] in
theorem unskew_cancel (f : Array19 E) : unskew (skew f) = f := by
  funext i j k
  simp only [skew, unskew, add_sub_cancel_right]

end
end MIPStar.Connes.Crown.Grid
