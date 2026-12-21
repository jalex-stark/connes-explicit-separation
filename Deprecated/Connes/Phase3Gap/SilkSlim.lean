import Deprecated.Connes.Phase3Gap.SilkSlimBase
import Deprecated.Connes.Phase3Gap.PineGame
import Deprecated.Connes.Phase3Gap.ElmGame
import Deprecated.Connes.Phase3Gap.OakGame
import Deprecated.Connes.Phase3Gap.AspenGame
import Deprecated.Connes.Phase3Gap.AshGame
import Deprecated.Connes.Phase3Wing.HeddleScore

/-! Declarations formerly in `Connes.Phase3Gap.SilkSlim` that no main theorem uses. -/

/-! The only row that needs another slot is row zero. It is
tested with one sign, so the reader can account for its error alone. -/
namespace MIPStar.Connes.Phase3Gap
open Square Crown Tradeoff
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

namespace Pine

theorem direct {i b : ℕ} {C : ℝ} (read : Point.Reading Braid.Frame.table C)
    (pc : 8 ≤ C) (hb : (14:ℝ)*14*(1035*C)^2 ≤ (2:ℝ)^b) (h : ¬ Point.Witness (tiny i)) :
    Bundle.Result small 14 14 13 13 (2*i+b) := by
  obtain ⟨G,_,⟨v⟩⟩ := Braid.solution
  have hg := Double.transfer Weft.Equal.valid v.base.nontrivial v.base.involution
    v.base.central (Braid.Frame.magic v) (Braid.Frame.fits v)
  exact Phase3Wing.Heddle.Slim.point_close (o:=shape) (s:=Weft.Equal.plan) (c:=Braid.Frame.table)
    (b:=b) v.base.nontrivial v.base.central hg layout first last
    Weft.Equal.valid once read pc hb h

end Pine

namespace Elm

end Elm

namespace Oak

end Oak

namespace Aspen

theorem direct {i b : ℕ} {C : ℝ} (read : Point.Reading Braid.Frame.table C)
    (pc : 8 ≤ C) (hb : (22:ℝ)*22*(1035*C)^2 ≤ (2:ℝ)^b) (h : ¬ Point.Witness (tiny i)) :
    Bundle.Result small 22 22 10 10 (2*i+b) := by
  obtain ⟨G,_,⟨v⟩⟩ := Braid.solution
  have hg := Double.transfer Weft.Equal.valid v.base.nontrivial v.base.involution
    v.base.central (Braid.Frame.magic v) (Braid.Frame.fits v)
  exact Phase3Wing.Heddle.Slim.point_close (o:=shape) (s:=Weft.Equal.plan) (c:=Braid.Frame.table)
    (b:=b) v.base.nontrivial v.base.central hg layout first last
    Weft.Equal.valid once read pc hb h

end Aspen

namespace Ash

theorem direct {i b : ℕ} {C : ℝ} (read : Point.Reading Braid.Frame.table C)
    (pc : 8 ≤ C) (hb : (42:ℝ)*41*(1035*C)^2 ≤ (2:ℝ)^b) (h : ¬ Point.Witness (tiny i)) :
    Bundle.Result small 42 41 7 7 (2*i+b) := by
  obtain ⟨G,_,⟨v⟩⟩ := Braid.solution
  have hg := Double.transfer Weft.Equal.valid v.base.nontrivial v.base.involution
    v.base.central (Braid.Frame.magic v) (Braid.Frame.fits v)
  exact Phase3Wing.Heddle.Slim.point_close (o:=shape) (s:=Weft.Equal.plan) (c:=Braid.Frame.table)
    (b:=b) v.base.nontrivial v.base.central hg layout first last
    Weft.Equal.valid once read pc hb h

end Ash

end MIPStar.Connes.Phase3Gap
