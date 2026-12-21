import Connes.Phase3Gap.NewForce
import Deprecated.Connes.Phase3Gap.Six
import Deprecated.Connes.Phase3Gap.TightForces
import Deprecated.Connes.FocusFold65Cycles
import Deprecated.Connes.CarryTrade

/-! Declarations formerly in `Connes.Phase3Gap.NewForce` that no main theorem uses. -/

/-! The sharper common normalization applies unchanged to any valid row move.
For the unmoved Fold65 program we use the focused reading, with the sum of
the sixteen squared error bounds controlling any restricted bit. -/
namespace MIPStar.Connes.Phase3Gap.Six
open Square Crown Weft Tradeoff Finset
noncomputable section
variable {n m t l d k r : ℕ} {ε : ℝ} {T : Rect d k} {c : Board n m}
set_option maxHeartbeats 1400000
set_option maxRecDepth 16384

theorem braidRows {s : Layout 51 l t} (g : s.Valid Braid.Frame.table) :
    Forces (s.board Braid.Frame.table) 25 := by
  intro d k r T ε u ht he
  obtain ⟨_,_,_,w,⟨q⟩⟩ := Tight.recover g u ht
  apply braid q w
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans (tiny_mul (by omega))

theorem saberRows {s : Layout 50 l t} (g : s.Valid Saber.table) :
    Forces (s.board Saber.table) 50 := by
  intro d k r T ε u ht he
  obtain ⟨_,_,_,w,⟨q⟩⟩ := Tight.recover g u ht
  apply saber q w
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans (tiny_mul (by omega))

theorem saberBase : Forces Single13x8.baseBoard 47 := by
  intro d k r T ε u ht he
  exact saber (source (c:=Saber.table) u) ht he

theorem braidBase : Forces Single14x8.baseBoard 22 := by
  intro d k r T ε u ht he
  exact braid (source (c:=Braid.Frame.table) u) ht he

theorem foldBase : Forces Single17x12.baseBoard 0 := by
  intro d k r T ε u ht he
  apply focused_at (b:=14) (attempt (source (c:=Fold65.table) u))
    Fold65.Fine.direct (by norm_num) (by decide) ht
  apply le_trans (b:=tiny (r+(0+13))/4) (div_le_div_of_nonneg_right he (by norm_num))
  rw [show tiny (r+14) = (1/2:ℝ)*tiny (r+(0+13)) by
    unfold tiny; rw [show r+14 = r+(0+13)+1 by omega,pow_succ,mul_comm]]
  linarith only [tiny_pos (r+(0+13))]

end
end MIPStar.Connes.Phase3Gap.Six
