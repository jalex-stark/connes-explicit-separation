import Connes.GapFormal.InspectedTrial
import Connes.Dinur.SecantTransfer

/-! Dinur/paper/costscaleprice.tex sec:scaleprice. The three rows now
operate on the same actual law. Keep the sharp rational bound until
after the supremum, then pay the packing tails once. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Connes.Dinur SecantRun
set_option maxHeartbeats 1200000

/-- The three cut rows have admissible skip parameters and nonnegative charge multipliers
(sec:scaleprice). -/
lemma rowSigns (i : Fin 3) :
    0 < (cuts i).q ∧ (cuts i).q ≤ 1 ∧ 0 ≤ (prices i).t := by
  fin_cases i <;> norm_num [cuts,prices,Inspect.Row.q,Inspect.den,c0,c1,c2,a0,a1,a2]

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty X] [Nonempty Y] {G : Game X Y A B} {a : Active X Y}

/-- No hypothesis about counts or success probabilities. Only the three single-trial inequalities
under their remaining question laws are needed (sec:scaleprice). -/
theorem scaled_power (ht : G.total ≠ 0) (hc : Comparison G)
    (d : ∀ i, Inspected G a (cuts i) (rates i) (prices i)) :
    (G.pow 4048).qValue ≤ 4992542905/9998852543 := by
  apply Game.qValue_le _ (by norm_num)
  intro ι κ _ _ _ _ S
  apply (win_le G a S).trans
  by_cases lo : 0.49 ≤ law G a S 0
  · apply uncapped (law_counts G a S ht) lo
    intro i
    obtain ⟨hq,hu,hp⟩ := rowSigns i
    exact (d i).test ht hc (by decide) hq hu hp S lo
  · exact (le_of_not_ge lo).trans (by norm_num)

end MIPStar.GapFormal.ScalePrice
