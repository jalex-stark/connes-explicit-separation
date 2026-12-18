import scratch.connes.CrownPadded
import scratch.connes.CrownImprove

/-! Relative smoothing. A dimension-independent bound at 2⁻⁴⁷²⁰. -/
namespace MIPStar.Connes.Crown

/-- The recovered square roots improve the four-unitary tolerance while
leaving the downstream reconstruction and compression argument intact. -/
theorem rigid_relative : Rigidity (tiny 4720) := by
  intro d _ B g
  obtain ⟨u,v⟩ := g.rapid le_rfl
  obtain ⟨A,hA⟩ := padded_of_ready B.H u
  obtain ⟨D,hD⟩ := padded_of_ready B.G v
  rw [← B.pad_h] at hA
  rw [← B.pad_g] at hD
  have m := g.padded.close_quarter (budget (by decide)) hA hD
  rw [B.pad_mark.1,B.pad_mark.2] at m
  exact unpad m

#print axioms rigid_relative

end MIPStar.Connes.Crown
