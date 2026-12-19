import Connes.Phase3Wing.HeddleBundle
import Connes.Phase3Gap.FourGame
import Connes.Phase3Gap.HexGame
import Connes.Phase3Gap.SeptGame
import Connes.Phase3Gap.OctGame
import Connes.Phase3Gap.BraidFiveGame
import Connes.Phase3Gap.BraidSixGame
import Connes.Phase3Gap.BraidSevenGame
import Connes.Phase3Gap.BraidNineGame
import Connes.Phase3Gap.WovenGame

/-! The only row that needs another slot is row zero. It is
tested with one sign, so the reader can account for its error alone. -/
namespace MIPStar.Connes.Phase3Gap
open Square Crown Tradeoff
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

namespace Four

theorem once : Phase3Wing.Heddle.Single plan Saber39x40.plan Saber.table := by
  intro i j h
  by_cases e : i.val = 0
  · have w : i = 0 := Fin.ext e
    rw [w]
    rfl
  · exact False.elim (h (by simp only [plan,if_neg e]))

theorem direct {i b : ℕ} {C : ℝ} (read : Point.Reading Saber.table C)
    (pc : 8 ≤ C) (hb : ((4:ℕ):ℝ)*((4:ℕ):ℝ)*(Phase3Wing.Heddle.Bundle.fee 0*C)^2 ≤ (2:ℝ)^b) (h : ¬ Point.Witness (tiny i)) :
    Bundle.Result small 4 4 46 46 (2*i+b) := by
  obtain ⟨G,_,⟨v⟩⟩ := BlockBias.Saber.solution
  have hg := Double.transfer Saber39x40.valid v.base.nontrivial v.base.involution
    v.base.central (Saber.magic v) (Saber.fits v)
  exact Phase3Wing.Heddle.Bundle.point_close (o:=shape) (s:=Saber39x40.plan) (c:=Saber.table)
    (p:=plan) (e:=0) (w:=b) v.base.nontrivial v.base.central hg valid
    Saber39x40.valid once read pc hb h

#print axioms direct
end Four

namespace Hex

theorem once : Phase3Wing.Heddle.Single plan Saber39x40.plan Saber.table := by
  intro i j h
  by_cases e : i.val = 0
  · have w : i = 0 := Fin.ext e
    rw [w]
    rfl
  · exact False.elim (h (by simp only [plan,if_neg e]))

theorem direct {i b : ℕ} {C : ℝ} (read : Point.Reading Saber.table C)
    (pc : 8 ≤ C) (hb : ((6:ℕ):ℝ)*((6:ℕ):ℝ)*(Phase3Wing.Heddle.Bundle.fee 0*C)^2 ≤ (2:ℝ)^b) (h : ¬ Point.Witness (tiny i)) :
    Bundle.Result small 6 6 31 31 (2*i+b) := by
  obtain ⟨G,_,⟨v⟩⟩ := BlockBias.Saber.solution
  have hg := Double.transfer Saber39x40.valid v.base.nontrivial v.base.involution
    v.base.central (Saber.magic v) (Saber.fits v)
  exact Phase3Wing.Heddle.Bundle.point_close (o:=shape) (s:=Saber39x40.plan) (c:=Saber.table)
    (p:=plan) (e:=0) (w:=b) v.base.nontrivial v.base.central hg valid
    Saber39x40.valid once read pc hb h

#print axioms direct
end Hex

namespace Sept

theorem once : Phase3Wing.Heddle.Single plan Saber39x40.plan Saber.table := by
  intro i j h
  by_cases e : i.val = 0
  · have w : i = 0 := Fin.ext e
    rw [w]
    rfl
  · exact False.elim (h (by simp only [plan,if_neg e]))

theorem direct {i b : ℕ} {C : ℝ} (read : Point.Reading Saber.table C)
    (pc : 8 ≤ C) (hb : ((7:ℕ):ℝ)*((7:ℕ):ℝ)*(Phase3Wing.Heddle.Bundle.fee 0*C)^2 ≤ (2:ℝ)^b) (h : ¬ Point.Witness (tiny i)) :
    Bundle.Result small 7 7 28 28 (2*i+b) := by
  obtain ⟨G,_,⟨v⟩⟩ := BlockBias.Saber.solution
  have hg := Double.transfer Saber39x40.valid v.base.nontrivial v.base.involution
    v.base.central (Saber.magic v) (Saber.fits v)
  exact Phase3Wing.Heddle.Bundle.point_close (o:=shape) (s:=Saber39x40.plan) (c:=Saber.table)
    (p:=plan) (e:=0) (w:=b) v.base.nontrivial v.base.central hg valid
    Saber39x40.valid once read pc hb h

#print axioms direct
end Sept

namespace Oct

theorem once : Phase3Wing.Heddle.Single plan Saber39x40.plan Saber.table := by
  intro i j h
  by_cases e : i.val = 0
  · have w : i = 0 := Fin.ext e
    rw [w]
    rfl
  · exact False.elim (h (by simp only [plan,if_neg e]))

theorem direct {i b : ℕ} {C : ℝ} (read : Point.Reading Saber.table C)
    (pc : 8 ≤ C) (hb : ((8:ℕ):ℝ)*((8:ℕ):ℝ)*(Phase3Wing.Heddle.Bundle.fee 0*C)^2 ≤ (2:ℝ)^b) (h : ¬ Point.Witness (tiny i)) :
    Bundle.Result small 8 8 25 25 (2*i+b) := by
  obtain ⟨G,_,⟨v⟩⟩ := BlockBias.Saber.solution
  have hg := Double.transfer Saber39x40.valid v.base.nontrivial v.base.involution
    v.base.central (Saber.magic v) (Saber.fits v)
  exact Phase3Wing.Heddle.Bundle.point_close (o:=shape) (s:=Saber39x40.plan) (c:=Saber.table)
    (p:=plan) (e:=0) (w:=b) v.base.nontrivial v.base.central hg valid
    Saber39x40.valid once read pc hb h

#print axioms direct
end Oct

namespace BraidFive

theorem once : Phase3Wing.Heddle.Single plan Weft.Equal.plan Braid.Frame.table := by
  intro i j h
  by_cases e : i.val = 0
  · have w : i = 0 := Fin.ext e
    rw [w]
    rfl
  · exact False.elim (h (by simp only [plan,if_neg e]))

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

theorem once : Phase3Wing.Heddle.Single plan Weft.Equal.plan Braid.Frame.table := by
  intro i j h
  by_cases e : i.val = 0
  · have w : i = 0 := Fin.ext e
    rw [w]
    rfl
  · exact False.elim (h (by simp only [plan,if_neg e]))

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

theorem once : Phase3Wing.Heddle.Single plan Weft.Equal.plan Braid.Frame.table := by
  intro i j h
  by_cases e : i.val = 0
  · have w : i = 0 := Fin.ext e
    rw [w]
    rfl
  · exact False.elim (h (by simp only [plan,if_neg e]))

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

theorem once : Phase3Wing.Heddle.Single plan Weft.Equal.plan Braid.Frame.table := by
  intro i j h
  by_cases e : i.val = 0
  · have w : i = 0 := Fin.ext e
    rw [w]
    rfl
  · exact False.elim (h (by simp only [plan,if_neg e]))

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

theorem once : Phase3Wing.Heddle.Single plan ShiftedBoard.plan Saber.table := by
  intro i j h
  by_cases e : i.val = 0
  · have w : i = 0 := Fin.ext e
    rw [w]
    rfl
  · exact False.elim (h (by simp only [plan,if_neg e]))

theorem direct {i b : ℕ} {C : ℝ} (read : Point.Reading Saber.table C)
    (pc : 8 ≤ C) (hb : ((4:ℕ):ℝ)*((4:ℕ):ℝ)*(Phase3Wing.Heddle.Bundle.fee 0*C)^2 ≤ (2:ℝ)^b) (h : ¬ Point.Witness (tiny i)) :
    Bundle.Result small 4 4 43 43 (2*i+b) := by
  obtain ⟨G,_,⟨v⟩⟩ := BlockBias.Saber.solution
  have hg := Double.transfer ShiftedBoard.valid v.base.nontrivial v.base.involution
    v.base.central (Saber.magic v) (Saber.fits v)
  exact Phase3Wing.Heddle.Bundle.point_close (o:=shape) (s:=ShiftedBoard.plan) (c:=Saber.table)
    (p:=plan) (e:=0) (w:=b) v.base.nontrivial v.base.central hg valid
    ShiftedBoard.valid once read pc hb h

#print axioms direct
end Woven

end MIPStar.Connes.Phase3Gap
