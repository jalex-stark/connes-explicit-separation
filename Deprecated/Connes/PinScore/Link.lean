import Deprecated.Connes.PinScore.Operators
import Deprecated.Connes.PinScore.Pack
import Deprecated.Connes.PinScore.Recovery

/-! The calibration bound for every commuting strategy and every requested pair. -/
namespace MIPStar.Connes.PinScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open Square Trit Clip
open BinaryScore
open scoped ComplexOrder

variable {l w : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (S : CoStrategy (Slot l w) (Slot l w) Bit Bit H)

variable [NeZero l] (s : Scheme l w)

theorem charge_eq (d : Draw l w) :
    charge s S.corr d = raw (S.alice (row d.1) 0)
      (S.alice (yes (s d.1).key) (s d.1).key.2) (S.bob (row d.1) 0)
      (S.bob (yes (s d.1).key) (s d.1).key.2) (S.bob (yes d.2) d.2.2) S.ψ := by
  simp only [charge,hit,label,otherChecks,no,penalty]
  simp only [observation,left_opp,right_opp,raw]
  ring

theorem floor (d : Draw l w) : 1 ≤ charge s S.corr d := by
  rw [charge_eq]
  exact calibrated (left_fx S _ _) (right_fx S _ _) (left_fx S _ _)
    (right_fx S _ _) (right_fx S _ _) (S.comm _ _ _ _) (S.comm _ _ _ _)
    (S.comm _ _ _ _) (S.comm _ _ _ _) (S.comm _ _ _ _) _

end MIPStar.Connes.PinScore
