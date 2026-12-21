import Connes.Phase3Gap.SilkBundle
import Deprecated.Connes.Phase3Wing.HeddleBundle
import Deprecated.Connes.Phase3Gap.FourGame
import Deprecated.Connes.Phase3Gap.HexGame
import Deprecated.Connes.Phase3Gap.SeptGame
import Deprecated.Connes.Phase3Gap.OctGame
import Deprecated.Connes.Phase3Gap.BraidFiveGame
import Deprecated.Connes.Phase3Gap.BraidSixGame
import Deprecated.Connes.Phase3Gap.BraidSevenGame
import Deprecated.Connes.Phase3Gap.BraidNineGame
import Deprecated.Connes.Phase3Gap.WovenGame

/-! Declarations formerly in `Connes.Phase3Gap.SilkBundle` that no main theorem uses. -/

/-! The only row that needs another slot is row zero. It is
tested with one sign, so the reader can account for its error alone. -/
namespace MIPStar.Connes.Phase3Gap
open Square Crown Tradeoff
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

namespace Four

end Four

namespace Hex

end Hex

namespace Sept

end Sept

namespace Oct

end Oct

namespace BraidFive

theorem direct {i b : ℕ} {C : ℝ} (read : Point.Reading Braid.Frame.table C)
    (pc : 8 ≤ C) (hb : ((5:ℕ):ℝ)*((5:ℕ):ℝ)*(Phase3Wing.Heddle.Bundle.fee 0*C)^2 ≤ (2:ℝ)^b) (h : ¬ Point.Witness (tiny i)) :
    Bundle.Result small 5 5 40 40 (2*i+b) := by
  obtain ⟨G,_,⟨v⟩⟩ := Braid.solution
  have hg := Double.transfer Weft.Equal.valid v.base.nontrivial v.base.involution
    v.base.central (Braid.Frame.magic v) (Braid.Frame.fits v)
  exact Phase3Wing.Heddle.Bundle.point_close (o:=shape) (s:=Weft.Equal.plan) (c:=Braid.Frame.table)
    (p:=plan) (e:=0) (w:=b) v.base.nontrivial v.base.central hg valid
    Weft.Equal.valid once read pc hb h

#print axioms direct
end BraidFive

namespace BraidSix

theorem direct {i b : ℕ} {C : ℝ} (read : Point.Reading Braid.Frame.table C)
    (pc : 8 ≤ C) (hb : ((6:ℕ):ℝ)*((6:ℕ):ℝ)*(Phase3Wing.Heddle.Bundle.fee 0*C)^2 ≤ (2:ℝ)^b) (h : ¬ Point.Witness (tiny i)) :
    Bundle.Result small 6 6 31 31 (2*i+b) := by
  obtain ⟨G,_,⟨v⟩⟩ := Braid.solution
  have hg := Double.transfer Weft.Equal.valid v.base.nontrivial v.base.involution
    v.base.central (Braid.Frame.magic v) (Braid.Frame.fits v)
  exact Phase3Wing.Heddle.Bundle.point_close (o:=shape) (s:=Weft.Equal.plan) (c:=Braid.Frame.table)
    (p:=plan) (e:=0) (w:=b) v.base.nontrivial v.base.central hg valid
    Weft.Equal.valid once read pc hb h

#print axioms direct
end BraidSix

namespace BraidSeven

theorem direct {i b : ℕ} {C : ℝ} (read : Point.Reading Braid.Frame.table C)
    (pc : 8 ≤ C) (hb : ((7:ℕ):ℝ)*((7:ℕ):ℝ)*(Phase3Wing.Heddle.Bundle.fee 0*C)^2 ≤ (2:ℝ)^b) (h : ¬ Point.Witness (tiny i)) :
    Bundle.Result small 7 7 28 28 (2*i+b) := by
  obtain ⟨G,_,⟨v⟩⟩ := Braid.solution
  have hg := Double.transfer Weft.Equal.valid v.base.nontrivial v.base.involution
    v.base.central (Braid.Frame.magic v) (Braid.Frame.fits v)
  exact Phase3Wing.Heddle.Bundle.point_close (o:=shape) (s:=Weft.Equal.plan) (c:=Braid.Frame.table)
    (p:=plan) (e:=0) (w:=b) v.base.nontrivial v.base.central hg valid
    Weft.Equal.valid once read pc hb h

#print axioms direct
end BraidSeven

namespace BraidNine

theorem direct {i b : ℕ} {C : ℝ} (read : Point.Reading Braid.Frame.table C)
    (pc : 8 ≤ C) (hb : ((9:ℕ):ℝ)*((9:ℕ):ℝ)*(Phase3Wing.Heddle.Bundle.fee 0*C)^2 ≤ (2:ℝ)^b) (h : ¬ Point.Witness (tiny i)) :
    Bundle.Result small 9 9 25 25 (2*i+b) := by
  obtain ⟨G,_,⟨v⟩⟩ := Braid.solution
  have hg := Double.transfer Weft.Equal.valid v.base.nontrivial v.base.involution
    v.base.central (Braid.Frame.magic v) (Braid.Frame.fits v)
  exact Phase3Wing.Heddle.Bundle.point_close (o:=shape) (s:=Weft.Equal.plan) (c:=Braid.Frame.table)
    (p:=plan) (e:=0) (w:=b) v.base.nontrivial v.base.central hg valid
    Weft.Equal.valid once read pc hb h

#print axioms direct
end BraidNine

namespace Woven

end Woven

end MIPStar.Connes.Phase3Gap
