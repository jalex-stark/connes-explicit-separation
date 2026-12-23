import Connes.HalfGap.Base
import Connes.HalfGap.Game.Binary
import Connes.HalfGap.Game.Marginal
import Connes.HalfGap.Game.Mask
import Connes.HalfGap.Game.Transfer

/-! The marginal overflow bounds with all truncation charged to failure. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Binary
open Connes.Dinur

private lemma answer {n : ℕ} {v : ℝ}
    (h : (10000000000-3668011)*S ≤ n*10000000000) (b : (n:ℝ) ≤ S*v) :
    1-v ≤ HalfGapRun.aTail := by
  have r : (9996331989 : ℝ)*S ≤ (n:ℝ)*10000000000 := by
    exact_mod_cast (show 9996331989*S ≤ n*10000000000 from h)
  apply (mul_le_mul_iff_right₀ sr).mp
  unfold HalfGapRun.aTail
  linarith only [r,b]

private lemma question {n : ℕ} {v : ℝ}
    (h : (10000000000-3005844)*S ≤ n*10000000000) (b : (n:ℝ) ≤ S*v) :
    1-v ≤ HalfGapRun.qTail := by
  have r : (9996994156 : ℝ)*S ≤ (n:ℝ)*10000000000 := by
    exact_mod_cast (show 9996994156*S ≤ n*10000000000 from h)
  apply (mul_le_mul_iff_right₀ sr).mp
  unfold HalfGapRun.qTail
  linarith only [r,b]

theorem q_tail : 1-repeatLaw Q 2843 (fit (4*1424048)) ≤ HalfGapRun.qTail :=
  question checkQ (q_lower.cdf mq (show Valid qOff by unfold Valid; decide +kernel) qLen _)

theorem a_tail : 1-repeatLaw A 2843 (fit 841480) ≤ HalfGapRun.aTail :=
  answer checkA (a_lower.cdf ma (show Valid aOff by unfold Valid; decide +kernel) aLen _)

end MIPStar.GapFormal.HalfGap.Binary
end
