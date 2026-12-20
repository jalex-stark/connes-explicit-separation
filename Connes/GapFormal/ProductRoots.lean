import Connes.GapFormal.CurveStep

/-! PRODUCT_CODE.md §4, correl.tex eq:update at correlation three fifths. -/
namespace MIPStar.GapFormal.ProductSchedule
open Connes.Dinur Connes.Dinur.Block
set_option maxRecDepth 32000
set_option maxHeartbeats 1200000

/-- A common exponent for the 15,000 factors. -/
theorem bound {X d : ℕ → ℝ} (h : Rate.Bounds 5 1 15000 X d) (m : Monotone X)
    (k : (M:ℝ) ≤ X 1) : 1216707876 ≤ X 15000 := by
  have v := RateCert.bound h m k 8800 18258028 1216707876000
    (by decide) (by decide) (by decide +kernel)
  norm_num only [Nat.cast_ofNat] at v
  linarith only [v]

end MIPStar.GapFormal.ProductSchedule
