import Connes.Phase3Weft.Stand
import Connes.Phase3Weft.Scoring
import Connes.Phase3Weft.Prices
import Connes.Fold65Size
import Connes.Fold65Perfect
import Connes.Braid.FrameSize
import Connes.Braid.FramePerfect
import Connes.SaberBoard
import Connes.Tradeoff.Saber39x40

/-! Read the six four-answer tables at any rectangular exclusion radius. -/
namespace MIPStar.Connes.Phase3Weft
open Square Weft Tradeoff Crown
variable {r : ℕ}
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem fold_of (h : ¬ Witness (tiny r)) :
    Result Fold65.table.game 65 45 238 (2*r+38) := by
  rw [show 2*r+38 = (r+14+1)*2+8 by omega]
  exact original_result Fold65.mass Fold65.commuting
    (Board.focus_score (b:=14) (w:=8) Fold65.Fine.direct (by norm_num)
      (by decide) (by rw [Fold65.mass]; decide) h)

theorem braid_of (h : ¬ Witness (tiny r)) :
    Result Braid.Frame.table.game 51 31 165 (2*r+64) := by
  rw [show 2*r+64 = (r+27+1)*2+8 by omega]
  exact original_result Braid.Frame.mass Braid.Frame.commuting
    (original_score (b:=27) (w:=8) Phase3Gap.Radius.first
      (by rw [Braid.Frame.mass]; decide) h)

theorem saber_of (h : ¬ Witness (tiny r)) :
    Result Saber.table.game 50 29 158 (2*r+104) := by
  rw [show 2*r+104 = (r+47+1)*2+8 by omega]
  exact original_result Saber.mass Saber.commuting
    (original_score (b:=47) (w:=8) Phase3Gap.Radius.fromSaber
      (by rw [Saber.mass]; decide) h)

theorem left_perfect : Weft.Perfect Saber39x40.board := by
  obtain ⟨G,_,⟨v⟩⟩ := BlockBias.Saber.solution
  exact play_perfect Saber39x40.valid v.base.nontrivial v.base.involution v.base.central
    (Saber.magic v) (Saber.fits v)

theorem equal_count : Weft.Equal.board.samples.length = 164 := by decide +kernel
theorem left_count : Saber39x40.board.samples.length = 157 := by decide +kernel
theorem right_count : Saber.Balance.board.samples.length = 157 := by decide +kernel

theorem equal_of (h : ¬ Witness (tiny r)) :
    Result Weft.Equal.board.game 41 41 164 (2*r+70) := by
  rw [show 2*r+70 = (r+13+18)*2+8 by omega]
  exact moved_result equal_count (by decide) Weft.Equal.perfect
    (moved_score (u:=Weft.Equal.board) (w:=8) (braidRows Weft.Equal.valid)
      (by rw [equal_count]; decide) h)

theorem smallerLeft_of (h : ¬ Witness (tiny r)) :
    Result Saber39x40.board.game 39 40 157 (2*r+110) := by
  rw [show 2*r+110 = (r+33+18)*2+8 by omega]
  exact moved_result left_count (by decide) left_perfect
    (moved_score (u:=Saber39x40.board) (w:=8) (saberRows Saber39x40.valid)
      (by rw [left_count]; decide) h)

theorem smallerRight_of (h : ¬ Witness (tiny r)) :
    Result Saber.Balance.board.game 40 39 157 (2*r+110) := by
  rw [show 2*r+110 = (r+33+18)*2+8 by omega]
  exact moved_result right_count (by decide) Saber.Balance.perfect
    (moved_score (u:=Saber.Balance.board) (w:=8) (saberRows Saber.Balance.valid)
      (by rw [right_count]; decide) h)

#print axioms fold_of
#print axioms braid_of
#print axioms saber_of
#print axioms equal_of
#print axioms smallerLeft_of
#print axioms smallerRight_of
end MIPStar.Connes.Phase3Weft
