module

public import Connes.CarryCut
public import Connes.ATCutMassFit.Smoother
public import Connes.SkewSwing
public import Connes.DoubleGames

@[expose] public section
/-! The signed weighted section, the 44-bit channel estimate, and the tighter
two-channel schedules give one common bound for the explicitly tabulated games. -/
namespace MIPStar.Connes.Carry
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
open Crown

/-- Six-generator smoothing uses the 60-bit schedule. -/
theorem denial : Heat.Denial 104 := by
  intro d hd B h
  exact ATCutMassFit.six44 (by
    intro n hn A a
    exact Skew.six_pair a (by decide) le_rfl) h

/-- Dimension-independent rectangular exclusion. -/
theorem no : ¬ Witness (tiny 192) := exclude denial

/-- The original game D of the paper, with its table unchanged. -/
theorem paper : Duo.Result Double.First.small 61 58 562 := by
  have h := Double.First.at_threshold (r:=192) no
  rw [show 2*192+178 = 562 by decide] at h
  exact h

#print axioms denial
#print axioms no
#print axioms paper
end MIPStar.Connes.Carry
