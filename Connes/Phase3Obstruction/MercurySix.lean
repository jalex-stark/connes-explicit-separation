import Connes.Phase3Obstruction.MercuryMain
import Connes.Phase3Obstruction.Mass57Budget
import Connes.Phase3Obstruction.Mass62Budget

/-! Verify the two input profiles for MercuryMain. -/
namespace MIPStar.Connes.Phase3Obstruction
open Crown AltPort Weighted Heat Terminal
set_option maxHeartbeats 1300000
set_option exponentiation.threshold 2048

theorem mercurySixFit : Mercury.Budget 8 15 Mass62.test Mass57.test (415/1000) (7/5) := by
  constructor
  · constructor <;> norm_num [Mass62.test,Mass62.tuned,Profile.rounding,tiny]
  · constructor <;> norm_num [Mass57.test,Mass57.tuned,Profile.rounding,tiny]
  all_goals norm_num [Mass62.test,Mass62.tuned,Mass57.test,Mass57.tuned,Mercury.backSq,
    Mercury.moment,Mercury.single,Mercury.frame,Mercury.edit,Profile.price,tiny]

end MIPStar.Connes.Phase3Obstruction
