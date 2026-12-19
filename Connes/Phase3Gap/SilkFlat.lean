import Connes.Phase3Wing.HeddleSingle
import Connes.Tradeoff.Single10
import Connes.Tradeoff.Single11
import Connes.Tradeoff.Single13x8
import Connes.Tradeoff.Single14x8
import Connes.Tradeoff.Single17x12
import Connes.Phase3Gap.MapleGame
import Connes.Phase3Gap.CedarGame
import Connes.Phase3Gap.FirGame
import Connes.Phase3Gap.SpruceGame

/-! Full products and partial alphabets with zero or more moved rows. -/
namespace MIPStar.Connes.Phase3Gap.Silk
open Square Crown Tradeoff
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768

theorem Single10_once : Phase3Wing.Heddle.Single Single10.plan Saber39x40.plan Saber.table := by
  intro i j h
  by_cases e : i.val = 0
  · have w : i = 0 := Fin.ext e
    rw [w]
    rfl
  · exact False.elim (h (by simp only [Single10.plan,if_neg e]))

theorem Single10_direct {i b : ℕ} {C : ℝ} (read : Point.Reading Saber.table C)
    (pc : 8 ≤ C) (hb : (10:ℝ)*10*(1035*C)^2 ≤ (2:ℝ)^b) (h : ¬ Point.Witness (tiny i)) :
    Tradeoff.Single.Result Single10.game 10 10 (2*i+b) := by
  obtain ⟨G,_,⟨v⟩⟩ := BlockBias.Saber.solution
  have hg := Double.transfer Saber39x40.valid v.base.nontrivial v.base.involution
    v.base.central (Saber.magic v) (Saber.fits v)
  exact Phase3Wing.Heddle.Single.close (p:=Single10.plan) (s:=Saber39x40.plan)
    (c:=Saber.table) (i:=i) (b:=b) (C:=C)
    v.base.nontrivial v.base.central hg Single10.layout
    Saber39x40.valid Single10_once read pc hb h

#print axioms Single10_direct

theorem Single11_once : Phase3Wing.Heddle.Single Single11.plan Weft.Equal.plan Braid.Frame.table := by
  intro i j h
  by_cases e : i.val = 0
  · have w : i = 0 := Fin.ext e
    rw [w]
    rfl
  · exact False.elim (h (by simp only [Single11.plan,if_neg e]))

theorem Single11_direct {i b : ℕ} {C : ℝ} (read : Point.Reading Braid.Frame.table C)
    (pc : 8 ≤ C) (hb : (11:ℝ)*11*(1035*C)^2 ≤ (2:ℝ)^b) (h : ¬ Point.Witness (tiny i)) :
    Tradeoff.Single.Result Single11.game 11 11 (2*i+b) := by
  obtain ⟨G,_,⟨v⟩⟩ := Braid.solution
  have hg := Double.transfer Weft.Equal.valid v.base.nontrivial v.base.involution
    v.base.central (Braid.Frame.magic v) (Braid.Frame.fits v)
  exact Phase3Wing.Heddle.Single.close (p:=Single11.plan) (s:=Weft.Equal.plan)
    (c:=Braid.Frame.table) (i:=i) (b:=b) (C:=C)
    v.base.nontrivial v.base.central hg Single11.layout
    Weft.Equal.valid Single11_once read pc hb h

#print axioms Single11_direct

theorem Single13x8_once : Phase3Wing.Heddle.Single (m:=29) (t:=0) Single13x8.plan Single13x8.layout0 Saber.table := by
  intro i j h
  by_cases e : i.val = 0
  · have w : i = 0 := Fin.ext e
    rw [w]
    rfl
  · exact False.elim (h (by simp only [Single13x8.plan,if_neg e]))

theorem Single13x8_direct {i b : ℕ} {C : ℝ} (read : Point.Reading Saber.table C)
    (pc : 8 ≤ C) (hb : (13:ℝ)*8*(1035*C)^2 ≤ (2:ℝ)^b) (h : ¬ Point.Witness (tiny i)) :
    Tradeoff.Single.Result Single13x8.game 13 8 (2*i+b) := by
  obtain ⟨G,_,⟨v⟩⟩ := BlockBias.Saber.solution
  have hg := Double.transfer Single13x8.valid0 v.base.nontrivial v.base.involution
    v.base.central (Saber.magic v) (Saber.fits v)
  exact Phase3Wing.Heddle.Single.close (p:=Single13x8.plan) (s:=Single13x8.layout0)
    (c:=Saber.table) (t:=0) (i:=i) (b:=b) (C:=C)
    v.base.nontrivial v.base.central hg Single13x8.layout
    Single13x8.valid0 Single13x8_once read pc hb h

#print axioms Single13x8_direct

theorem Single14x8_once : Phase3Wing.Heddle.Single (m:=31) (t:=0) Single14x8.plan Single14x8.layout0 Braid.Frame.table := by
  intro i j h
  by_cases e : i.val = 0
  · have w : i = 0 := Fin.ext e
    rw [w]
    rfl
  · exact False.elim (h (by simp only [Single14x8.plan,if_neg e]))

theorem Single14x8_direct {i b : ℕ} {C : ℝ} (read : Point.Reading Braid.Frame.table C)
    (pc : 8 ≤ C) (hb : (14:ℝ)*8*(1035*C)^2 ≤ (2:ℝ)^b) (h : ¬ Point.Witness (tiny i)) :
    Tradeoff.Single.Result Single14x8.game 14 8 (2*i+b) := by
  obtain ⟨G,_,⟨v⟩⟩ := Braid.solution
  have hg := Double.transfer Single14x8.valid0 v.base.nontrivial v.base.involution
    v.base.central (Braid.Frame.magic v) (Braid.Frame.fits v)
  exact Phase3Wing.Heddle.Single.close (p:=Single14x8.plan) (s:=Single14x8.layout0)
    (c:=Braid.Frame.table) (t:=0) (i:=i) (b:=b) (C:=C)
    v.base.nontrivial v.base.central hg Single14x8.layout
    Single14x8.valid0 Single14x8_once read pc hb h

#print axioms Single14x8_direct

theorem Single17x12_once : Phase3Wing.Heddle.Single (m:=45) (t:=0) Single17x12.plan Single17x12.layout0 Fold65.table := by
  intro i j h
  by_cases e : i.val = 0
  · have w : i = 0 := Fin.ext e
    rw [w]
    rfl
  · exact False.elim (h (by simp only [Single17x12.plan,if_neg e]))

theorem Single17x12_direct {i b : ℕ} {C : ℝ} (read : Point.Reading Fold65.table C)
    (pc : 8 ≤ C) (hb : (17:ℝ)*12*(1035*C)^2 ≤ (2:ℝ)^b) (h : ¬ Point.Witness (tiny i)) :
    Tradeoff.Single.Result Single17x12.game 17 12 (2*i+b) := by
  obtain ⟨G,_,⟨v⟩⟩ := Crown.solution
  have hg := Double.transfer Single17x12.valid0 v.nontrivial v.involution
    v.central (Fold65.magic v) (Fold65.fits v)
  exact Phase3Wing.Heddle.Single.close (p:=Single17x12.plan) (s:=Single17x12.layout0)
    (c:=Fold65.table) (t:=0) (i:=i) (b:=b) (C:=C)
    v.nontrivial v.central hg Single17x12.layout
    Single17x12.valid0 Single17x12_once read pc hb h

#print axioms Single17x12_direct

theorem Maple_once : Phase3Wing.Heddle.Single (m:=45) (t:=0) Maple.plan Single17x12.layout0 Fold65.table := by
  intro i j h
  by_cases e : i.val = 0
  · have w : i = 0 := Fin.ext e
    rw [w]
    rfl
  · exact False.elim (h (by simp only [Maple.plan,if_neg e]))

theorem Maple_direct {i b : ℕ} {C : ℝ} (read : Point.Reading Fold65.table C)
    (pc : 8 ≤ C) (hb : (23:ℝ)*16*(1035*C)^2 ≤ (2:ℝ)^b) (h : ¬ Point.Witness (tiny i)) :
    Bundle.Result Maple.small 23 16 13 13 (2*i+b) := by
  obtain ⟨G,_,⟨v⟩⟩ := Crown.solution
  have hg := Double.transfer Single17x12.valid0 v.nontrivial v.involution
    v.central (Fold65.magic v) (Fold65.fits v)
  exact Phase3Wing.Heddle.Slim.point_close (o:=Maple.shape) (p:=Maple.plan) (s:=Single17x12.layout0)
    (c:=Fold65.table) (t:=0) (i:=i) (b:=b) (C:=C)
    v.nontrivial v.central hg Maple.layout Maple.first Maple.last
    Single17x12.valid0 Maple_once read pc hb h

#print axioms Maple_direct

theorem Cedar_once : Phase3Wing.Heddle.Single (m:=45) (t:=0) Cedar.plan Single17x12.layout0 Fold65.table := by
  intro i j h
  by_cases e : i.val = 0
  · have w : i = 0 := Fin.ext e
    rw [w]
    rfl
  · exact False.elim (h (by simp only [Cedar.plan,if_neg e]))

theorem Cedar_direct {i b : ℕ} {C : ℝ} (read : Point.Reading Fold65.table C)
    (pc : 8 ≤ C) (hb : (34:ℝ)*23*(1035*C)^2 ≤ (2:ℝ)^b) (h : ¬ Point.Witness (tiny i)) :
    Bundle.Result Cedar.small 34 23 10 10 (2*i+b) := by
  obtain ⟨G,_,⟨v⟩⟩ := Crown.solution
  have hg := Double.transfer Single17x12.valid0 v.nontrivial v.involution
    v.central (Fold65.magic v) (Fold65.fits v)
  exact Phase3Wing.Heddle.Slim.point_close (o:=Cedar.shape) (p:=Cedar.plan) (s:=Single17x12.layout0)
    (c:=Fold65.table) (t:=0) (i:=i) (b:=b) (C:=C)
    v.nontrivial v.central hg Cedar.layout Cedar.first Cedar.last
    Single17x12.valid0 Cedar_once read pc hb h

#print axioms Cedar_direct

theorem Fir_once : Phase3Wing.Heddle.Single (m:=45) (t:=0) Fir.plan Single17x12.layout0 Fold65.table := by
  intro i j h
  by_cases e : i.val = 0
  · have w : i = 0 := Fin.ext e
    rw [w]
    rfl
  · exact False.elim (h (by simp only [Fir.plan,if_neg e]))

theorem Fir_direct {i b : ℕ} {C : ℝ} (read : Point.Reading Fold65.table C)
    (pc : 8 ≤ C) (hb : (67:ℝ)*45*(1035*C)^2 ≤ (2:ℝ)^b) (h : ¬ Point.Witness (tiny i)) :
    Bundle.Result Fir.small 67 45 7 7 (2*i+b) := by
  obtain ⟨G,_,⟨v⟩⟩ := Crown.solution
  have hg := Double.transfer Single17x12.valid0 v.nontrivial v.involution
    v.central (Fold65.magic v) (Fold65.fits v)
  exact Phase3Wing.Heddle.Slim.point_close (o:=Fir.shape) (p:=Fir.plan) (s:=Single17x12.layout0)
    (c:=Fold65.table) (t:=0) (i:=i) (b:=b) (C:=C)
    v.nontrivial v.central hg Fir.layout Fir.first Fir.last
    Single17x12.valid0 Fir_once read pc hb h

#print axioms Fir_direct

theorem Spruce_once : Phase3Wing.Heddle.Single (m:=31) (t:=0) Spruce.plan Single14x8.layout0 Braid.Frame.table := by
  intro i j h
  by_cases e : i.val = 0
  · have w : i = 0 := Fin.ext e
    rw [w]
    rfl
  · exact False.elim (h (by simp only [Spruce.plan,if_neg e]))

theorem Spruce_direct {i b : ℕ} {C : ℝ} (read : Point.Reading Braid.Frame.table C)
    (pc : 8 ≤ C) (hb : (18:ℝ)*11*(1035*C)^2 ≤ (2:ℝ)^b) (h : ¬ Point.Witness (tiny i)) :
    Bundle.Result Spruce.small 18 11 13 13 (2*i+b) := by
  obtain ⟨G,_,⟨v⟩⟩ := Braid.solution
  have hg := Double.transfer Single14x8.valid0 v.base.nontrivial v.base.involution
    v.base.central (Braid.Frame.magic v) (Braid.Frame.fits v)
  exact Phase3Wing.Heddle.Slim.point_close (o:=Spruce.shape) (p:=Spruce.plan) (s:=Single14x8.layout0)
    (c:=Braid.Frame.table) (t:=0) (i:=i) (b:=b) (C:=C)
    v.base.nontrivial v.base.central hg Spruce.layout Spruce.first Spruce.last
    Single14x8.valid0 Spruce_once read pc hb h

#print axioms Spruce_direct
end MIPStar.Connes.Phase3Gap.Silk
