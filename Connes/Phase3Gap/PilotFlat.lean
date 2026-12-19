import Connes.Phase3Gap.SilkFlat
import Connes.Phase3Gap.PilotSingle

namespace MIPStar.Connes.Phase3Gap.Silk
open Square Crown Tradeoff
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768

theorem Single11_fixed {i b : ℕ} {C : ℝ} (read : Phase3Wing.Ray.Excludes Braid.Frame.table C i)
    (pc : 8 ≤ C) (hb : (11:ℝ)*11*(1035*C)^2 ≤ (2:ℝ)^b) :
    Tradeoff.Single.Result Single11.game 11 11 (2*i+b) := by
  obtain ⟨G,_,⟨v⟩⟩ := Braid.solution
  have hg := Double.transfer Weft.Equal.valid v.base.nontrivial v.base.involution
    v.base.central (Braid.Frame.magic v) (Braid.Frame.fits v)
  exact Phase3Wing.Heddle.Single.fixed_close (p:=Single11.plan) (s:=Weft.Equal.plan)
    (c:=Braid.Frame.table) (i:=i) (b:=b) (C:=C)
    v.base.nontrivial v.base.central hg Single11.layout
    Weft.Equal.valid Single11_once read pc hb

#print axioms Single11_fixed

theorem Single14x8_fixed {i b : ℕ} {C : ℝ} (read : Phase3Wing.Ray.Excludes Braid.Frame.table C i)
    (pc : 8 ≤ C) (hb : (14:ℝ)*8*(1035*C)^2 ≤ (2:ℝ)^b) :
    Tradeoff.Single.Result Single14x8.game 14 8 (2*i+b) := by
  obtain ⟨G,_,⟨v⟩⟩ := Braid.solution
  have hg := Double.transfer Single14x8.valid0 v.base.nontrivial v.base.involution
    v.base.central (Braid.Frame.magic v) (Braid.Frame.fits v)
  exact Phase3Wing.Heddle.Single.fixed_close (p:=Single14x8.plan) (s:=Single14x8.layout0)
    (c:=Braid.Frame.table) (t:=0) (i:=i) (b:=b) (C:=C)
    v.base.nontrivial v.base.central hg Single14x8.layout
    Single14x8.valid0 Single14x8_once read pc hb

#print axioms Single14x8_fixed

theorem Single17x12_fixed {i b : ℕ} {C : ℝ} (read : Phase3Wing.Ray.Excludes Fold65.table C i)
    (pc : 8 ≤ C) (hb : (17:ℝ)*12*(1035*C)^2 ≤ (2:ℝ)^b) :
    Tradeoff.Single.Result Single17x12.game 17 12 (2*i+b) := by
  obtain ⟨G,_,⟨v⟩⟩ := Crown.solution
  have hg := Double.transfer Single17x12.valid0 v.nontrivial v.involution
    v.central (Fold65.magic v) (Fold65.fits v)
  exact Phase3Wing.Heddle.Single.fixed_close (p:=Single17x12.plan) (s:=Single17x12.layout0)
    (c:=Fold65.table) (t:=0) (i:=i) (b:=b) (C:=C)
    v.nontrivial v.central hg Single17x12.layout
    Single17x12.valid0 Single17x12_once read pc hb

#print axioms Single17x12_fixed

theorem Maple_fixed {i b : ℕ} {C : ℝ} (read : Phase3Wing.Ray.Excludes Fold65.table C i)
    (pc : 8 ≤ C) (hb : (23:ℝ)*16*(1035*C)^2 ≤ (2:ℝ)^b) :
    Bundle.Result Maple.small 23 16 13 13 (2*i+b) := by
  obtain ⟨G,_,⟨v⟩⟩ := Crown.solution
  have hg := Double.transfer Single17x12.valid0 v.nontrivial v.involution
    v.central (Fold65.magic v) (Fold65.fits v)
  exact Phase3Wing.Heddle.Slim.fixed_close (o:=Maple.shape) (p:=Maple.plan) (s:=Single17x12.layout0)
    (c:=Fold65.table) (t:=0) (i:=i) (b:=b) (C:=C)
    v.nontrivial v.central hg Maple.layout Maple.first Maple.last
    Single17x12.valid0 Maple_once read pc hb

#print axioms Maple_fixed

theorem Cedar_fixed {i b : ℕ} {C : ℝ} (read : Phase3Wing.Ray.Excludes Fold65.table C i)
    (pc : 8 ≤ C) (hb : (34:ℝ)*23*(1035*C)^2 ≤ (2:ℝ)^b) :
    Bundle.Result Cedar.small 34 23 10 10 (2*i+b) := by
  obtain ⟨G,_,⟨v⟩⟩ := Crown.solution
  have hg := Double.transfer Single17x12.valid0 v.nontrivial v.involution
    v.central (Fold65.magic v) (Fold65.fits v)
  exact Phase3Wing.Heddle.Slim.fixed_close (o:=Cedar.shape) (p:=Cedar.plan) (s:=Single17x12.layout0)
    (c:=Fold65.table) (t:=0) (i:=i) (b:=b) (C:=C)
    v.nontrivial v.central hg Cedar.layout Cedar.first Cedar.last
    Single17x12.valid0 Cedar_once read pc hb

#print axioms Cedar_fixed

theorem Fir_fixed {i b : ℕ} {C : ℝ} (read : Phase3Wing.Ray.Excludes Fold65.table C i)
    (pc : 8 ≤ C) (hb : (67:ℝ)*45*(1035*C)^2 ≤ (2:ℝ)^b) :
    Bundle.Result Fir.small 67 45 7 7 (2*i+b) := by
  obtain ⟨G,_,⟨v⟩⟩ := Crown.solution
  have hg := Double.transfer Single17x12.valid0 v.nontrivial v.involution
    v.central (Fold65.magic v) (Fold65.fits v)
  exact Phase3Wing.Heddle.Slim.fixed_close (o:=Fir.shape) (p:=Fir.plan) (s:=Single17x12.layout0)
    (c:=Fold65.table) (t:=0) (i:=i) (b:=b) (C:=C)
    v.nontrivial v.central hg Fir.layout Fir.first Fir.last
    Single17x12.valid0 Fir_once read pc hb

#print axioms Fir_fixed

theorem Spruce_fixed {i b : ℕ} {C : ℝ} (read : Phase3Wing.Ray.Excludes Braid.Frame.table C i)
    (pc : 8 ≤ C) (hb : (18:ℝ)*11*(1035*C)^2 ≤ (2:ℝ)^b) :
    Bundle.Result Spruce.small 18 11 13 13 (2*i+b) := by
  obtain ⟨G,_,⟨v⟩⟩ := Braid.solution
  have hg := Double.transfer Single14x8.valid0 v.base.nontrivial v.base.involution
    v.base.central (Braid.Frame.magic v) (Braid.Frame.fits v)
  exact Phase3Wing.Heddle.Slim.fixed_close (o:=Spruce.shape) (p:=Spruce.plan) (s:=Single14x8.layout0)
    (c:=Braid.Frame.table) (t:=0) (i:=i) (b:=b) (C:=C)
    v.base.nontrivial v.base.central hg Spruce.layout Spruce.first Spruce.last
    Single14x8.valid0 Spruce_once read pc hb

#print axioms Spruce_fixed

end MIPStar.Connes.Phase3Gap.Silk
