import Connes.Phase3Wing.HeddleSlim
import Deprecated.Connes.Phase3Gap.PineGameBase
import Deprecated.Connes.Phase3Gap.ElmGameBase
import Deprecated.Connes.Phase3Gap.OakGameBase
import Deprecated.Connes.Phase3Gap.AspenGameBase
import Deprecated.Connes.Phase3Gap.AshGameBase

/-! The only row that needs another slot is row zero. It is
tested with one sign, so the reader can account for its error alone. -/
namespace MIPStar.Connes.Phase3Gap
open Square Crown Tradeoff
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

namespace Pine

theorem once : Phase3Wing.Heddle.Single plan Weft.Equal.plan Braid.Frame.table := by
  intro i j h
  by_cases e : i.val = 0
  · have w : i = 0 := Fin.ext e
    rw [w]
    rfl
  · exact False.elim (h (by simp only [plan,if_neg e]))

end Pine

namespace Elm

theorem once : Phase3Wing.Heddle.Single plan Saber39x40.plan Saber.table := by
  intro i j h
  by_cases e : i.val = 0
  · have w : i = 0 := Fin.ext e
    rw [w]
    rfl
  · exact False.elim (h (by simp only [plan,if_neg e]))

theorem direct {i b : ℕ} {C : ℝ} (read : Point.Reading Saber.table C)
    (pc : 8 ≤ C) (hb : (20:ℝ)*20*(1035*C)^2 ≤ (2:ℝ)^b) (h : ¬ Point.Witness (tiny i)) :
    Bundle.Result small 20 20 10 10 (2*i+b) := by
  obtain ⟨G,_,⟨v⟩⟩ := BlockBias.Saber.solution
  have hg := Double.transfer Saber39x40.valid v.base.nontrivial v.base.involution
    v.base.central (Saber.magic v) (Saber.fits v)
  exact Phase3Wing.Heddle.Slim.point_close (o:=shape) (s:=Saber39x40.plan) (c:=Saber.table)
    (b:=b) v.base.nontrivial v.base.central hg layout first last
    Saber39x40.valid once read pc hb h

end Elm

namespace Oak

theorem once : Phase3Wing.Heddle.Single plan Saber39x40.plan Saber.table := by
  intro i j h
  by_cases e : i.val = 0
  · have w : i = 0 := Fin.ext e
    rw [w]
    rfl
  · exact False.elim (h (by simp only [plan,if_neg e]))

theorem direct {i b : ℕ} {C : ℝ} (read : Point.Reading Saber.table C)
    (pc : 8 ≤ C) (hb : (40:ℝ)*40*(1035*C)^2 ≤ (2:ℝ)^b) (h : ¬ Point.Witness (tiny i)) :
    Bundle.Result small 40 40 7 7 (2*i+b) := by
  obtain ⟨G,_,⟨v⟩⟩ := BlockBias.Saber.solution
  have hg := Double.transfer Saber39x40.valid v.base.nontrivial v.base.involution
    v.base.central (Saber.magic v) (Saber.fits v)
  exact Phase3Wing.Heddle.Slim.point_close (o:=shape) (s:=Saber39x40.plan) (c:=Saber.table)
    (b:=b) v.base.nontrivial v.base.central hg layout first last
    Saber39x40.valid once read pc hb h

end Oak

namespace Aspen

theorem once : Phase3Wing.Heddle.Single plan Weft.Equal.plan Braid.Frame.table := by
  intro i j h
  by_cases e : i.val = 0
  · have w : i = 0 := Fin.ext e
    rw [w]
    rfl
  · exact False.elim (h (by simp only [plan,if_neg e]))

end Aspen

namespace Ash

theorem once : Phase3Wing.Heddle.Single plan Weft.Equal.plan Braid.Frame.table := by
  intro i j h
  by_cases e : i.val = 0
  · have w : i = 0 := Fin.ext e
    rw [w]
    rfl
  · exact False.elim (h (by simp only [plan,if_neg e]))

end Ash

end MIPStar.Connes.Phase3Gap
