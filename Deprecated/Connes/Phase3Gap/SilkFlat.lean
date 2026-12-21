import Connes.Phase3Gap.SilkFlat
import Deprecated.Connes.Phase3Gap.MapleGame
import Deprecated.Connes.Phase3Gap.CedarGame
import Deprecated.Connes.Phase3Gap.FirGame
import Deprecated.Connes.Phase3Gap.SpruceGame

/-! Declarations formerly in `Connes.Phase3Gap.SilkFlat` that no main theorem uses. -/

/-! Full products and partial alphabets with zero or more moved rows. -/
namespace MIPStar.Connes.Phase3Gap.Silk
open Square Crown Tradeoff
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768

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
