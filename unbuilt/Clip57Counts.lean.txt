import scratch.connes.Clip57
import scratch.connes.ClipWins

/-! CLIP §5. The exact weight and winning-answer counts in the
exported game follow from a local check of each question. -/
namespace MIPStar.Connes.Clip57

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1500000 in
theorem unique : Clip.distinct scheme = true := by decide

theorem exact_count : game.weights.length = 424 ∧ game.wins.length = 1546 := by
  refine ⟨(Clip.weight_count unique).trans count,?_⟩
  have e := Clip.win_count unique
  rw [count] at e
  change (Clip.game scheme).wins.length = 1546
  omega

#print axioms exact_count

end MIPStar.Connes.Clip57
