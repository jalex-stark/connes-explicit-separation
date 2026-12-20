import Connes.GapFormal.Price

/-! Dinur/paper/schedules.tex, direct binary row. Each root is rounded
up at scale 10^12 and verified by an exact comparison of squares.
No numerical oracle is imported. -/
noncomputable section
namespace MIPStar.GapFormal.Affine
open MIPStar.Connes.Dinur BridgePath
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

/-- Eight squared charges for the first closed trial (sec:schedules). -/
lemma caps66 : Caps (Rates.bits 66 66 34 33 14 2 5 2)
    (84957342/10^12) (1953065395/10^12) (18688124/10^12) (18688124/10^12)
    (42478753/10^12) (42478753/10^12) (976534560/10^12) (976534560/10^12) := by
  constructor <;> rw [Real.sqrt_le_iff] <;>
    norm_num [Rates.bits, Rates.ratio, Rates.survival, max_def]

/-- Eight squared charges for the second closed trial (sec:schedules). -/
lemma caps59 : Caps (Rates.bits 59 59 30 29 10 2 3 2)
    (114186322/10^12) (1380393419/10^12) (52857996/10^12) (52857996/10^12)
    (80742000/10^12) (80742000/10^12) (976086479/10^12) (976086479/10^12) := by
  constructor <;> rw [Real.sqrt_le_iff] <;>
    norm_num [Rates.bits, Rates.ratio, Rates.survival, max_def]

/-- Eight squared charges for the terminal trial (sec:schedules). -/
lemma caps31 : Caps (Rates.bits 31 31 16 14 9 2 3 1)
    (14616072193/10^12) (124879775554/10^12) (4784177905/10^12) (2762146401/10^12)
    (13638979050/10^12) (10416703885/10^12) (89000357005/10^12) (89000357005/10^12) := by
  constructor <;> rw [Real.sqrt_le_iff] <;>
    norm_num [Rates.bits, Rates.ratio, Rates.survival, max_def]

/-- First closed row. The stronger Ticket input can be used directly (sec:schedules). -/
theorem cap66 :
    let z := (Rates.bits 66 66 34 33 14 2 5 2).closedPrice (bias 3000 600)
    z^2 / (1-4342/1000000+z^2) ≤ 0.000392 := by
  apply closed_cap (y:=0.019703) _ (by norm_num) _ (by norm_num) (by norm_num)
  apply caps66.closed (y:=1936491673104/10^12)
  · rw [Real.sqrt_le_iff]; norm_num [bias, max_def]
  · norm_num [rationalChord]

/-- Second closed row (sec:schedules). -/
theorem cap59 :
    let z := (Rates.bits 59 59 30 29 10 2 3 2).closedPrice (bias 160 40)
    z^2 / (1-0.000392+z^2) ≤ 0.000317 := by
  apply closed_cap (y:=0.017778) _ (by norm_num) _ (by norm_num) (by norm_num)
  apply caps59.closed (y:=1732050807569/10^12)
  · rw [Real.sqrt_le_iff]; norm_num [bias, max_def]
  · norm_num [rationalChord]

/-- Terminal coefficient at exactly the previous stage's output bound (sec:schedules). -/
theorem cap31 :
    (Rates.bits 31 31 16 14 9 2 3 1).endPrice (bias 96 32) 0.000317 ≤ 0.964607 := by
  apply caps31.terminal (y:=1060492043818/10^12)
  · rw [Real.sqrt_le_iff]; norm_num [bias, max_def]
  · norm_num [rationalChord]

#print axioms cap66
#print axioms cap59
#print axioms cap31
end MIPStar.GapFormal.Affine
