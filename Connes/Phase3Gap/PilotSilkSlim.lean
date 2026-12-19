import Connes.Phase3Gap.SilkSlim
import Connes.Phase3Gap.PilotSingle

namespace MIPStar.Connes.Phase3Gap
open Square Crown Tradeoff
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768
namespace Pine

theorem fixed {i b : ℕ} {C : ℝ} (read : Phase3Wing.Ray.Excludes Braid.Frame.table C i)
    (pc : 8 ≤ C) (hb : (14:ℝ)*14*(1035*C)^2 ≤ (2:ℝ)^b) :
    Bundle.Result small 14 14 13 13 (2*i+b) := by
  obtain ⟨G,_,⟨v⟩⟩ := Braid.solution
  have hg := Double.transfer Weft.Equal.valid v.base.nontrivial v.base.involution
    v.base.central (Braid.Frame.magic v) (Braid.Frame.fits v)
  exact Phase3Wing.Heddle.Slim.fixed_close (o:=shape) (s:=Weft.Equal.plan) (c:=Braid.Frame.table)
    (b:=b) v.base.nontrivial v.base.central hg layout first last
    Weft.Equal.valid once read pc hb

#print axioms fixed

end Pine

namespace Aspen

theorem fixed {i b : ℕ} {C : ℝ} (read : Phase3Wing.Ray.Excludes Braid.Frame.table C i)
    (pc : 8 ≤ C) (hb : (22:ℝ)*22*(1035*C)^2 ≤ (2:ℝ)^b) :
    Bundle.Result small 22 22 10 10 (2*i+b) := by
  obtain ⟨G,_,⟨v⟩⟩ := Braid.solution
  have hg := Double.transfer Weft.Equal.valid v.base.nontrivial v.base.involution
    v.base.central (Braid.Frame.magic v) (Braid.Frame.fits v)
  exact Phase3Wing.Heddle.Slim.fixed_close (o:=shape) (s:=Weft.Equal.plan) (c:=Braid.Frame.table)
    (b:=b) v.base.nontrivial v.base.central hg layout first last
    Weft.Equal.valid once read pc hb

#print axioms fixed

end Aspen

namespace Ash

theorem fixed {i b : ℕ} {C : ℝ} (read : Phase3Wing.Ray.Excludes Braid.Frame.table C i)
    (pc : 8 ≤ C) (hb : (42:ℝ)*41*(1035*C)^2 ≤ (2:ℝ)^b) :
    Bundle.Result small 42 41 7 7 (2*i+b) := by
  obtain ⟨G,_,⟨v⟩⟩ := Braid.solution
  have hg := Double.transfer Weft.Equal.valid v.base.nontrivial v.base.involution
    v.base.central (Braid.Frame.magic v) (Braid.Frame.fits v)
  exact Phase3Wing.Heddle.Slim.fixed_close (o:=shape) (s:=Weft.Equal.plan) (c:=Braid.Frame.table)
    (b:=b) v.base.nontrivial v.base.central hg layout first last
    Weft.Equal.valid once read pc hb

#print axioms fixed

end Ash

end MIPStar.Connes.Phase3Gap
