import Connes.Phase3Weft.Scoring
import Deprecated.Connes.FocusBoard
import Deprecated.Connes.WeftGame

/-! Declarations formerly in `Connes.Phase3Weft.Scoring` that no main theorem uses. -/

/-! Four answers per player. The original square boards use the whole
loss of a question pair. The moved boards also have a direct score
from any Weft.Forces theorem, using their finite pair lists. -/
namespace MIPStar.Connes.Phase3Weft
open Square Weft Crown AltPort Finset
noncomputable section
variable {n m r b w p : ℕ} {c : Board n m} {u : Play n m}
set_option maxHeartbeats 1300000

def Reading (c : Board n m) (b : ℕ) : Prop :=
  ∀ {D K r : ℕ} {Y : Rect D K} {η : ℝ}, Attempt c Y η → size Y = 1 →
    2^b*η ≤ tiny r → Witness (tiny r)

theorem original_score (read : Reading c b) (hw : c.samples.length ≤ 2^w)
    (g : ¬ Witness (tiny r)) : c.game.qValue ≤ 1 - tiny ((r+b+1)*2+w) := by
  rw [← c.spec_game]
  apply c.spec.played.qValue_le (sub_nonneg.mpr (tiny_one _))
  intro ι κ _ _ _ _ S
  by_contra! h
  obtain ⟨d,k,_,_,T,P,Q,ht,hp,hq,e⟩ := Dilate.rectangular S
  let a := r+b+1
  apply g
  apply read (η:=2*tiny a) (Y:=T) _ ht
  · rw [← mul_assoc,← pow_succ]
    exact tiny_mul (by omega)
  refine ⟨fun x => ⟨P x,hp x⟩,fun y => ⟨Q y,hq y⟩,by have := tiny_pos a; positivity,?_⟩
  intro x y u s f mask _ pass
  rw [mul_div_cancel_left₀ _ (by norm_num)]
  apply restricted _ (tiny_pos a).le _ _ _ pass
  exact Energy.from_table c.spec S.corr_isProb ((c.sampled x y).mpr u)
    hw (sub_le_comm.mp h.le) (e x y)

theorem moved_score (force : Forces u b) (hw : u.samples.length ≤ 2^w)
    (g : ¬ Witness (tiny r)) : u.game.qValue ≤ 1 - tiny ((r+b+18)*2+w) := by
  rw [← spec_game]
  apply (spec u).played.qValue_le (sub_nonneg.mpr (tiny_one _))
  intro ι κ _ _ _ _ S
  by_contra! h
  obtain ⟨d,k,_,_,T,P,Q,ht,hp,hq,e⟩ := Dilate.rectangular S
  let a := r+b+18
  apply g
  apply force (ε:=32*tiny a) (T:=T) _ ht
  · rw [show (32:ℝ) = 2^5 by norm_num]
    exact tiny_mul (by omega)
  refine ⟨fun x => ⟨P x,hp x⟩,fun y => ⟨Q y,hq y⟩,by have := tiny_pos a; positivity,?_⟩
  intro x y f i j z
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply to_amplitude (w:=w) (rectHSNorm_nonneg _ _)
  apply (e x y i j).le.trans
  apply ((spec u).event S.corr_isProb ((u.sampled x y).mpr f) z).trans
  exact mul_le_mul (by exact_mod_cast hw) (sub_le_comm.mp h.le)
    (sub_nonneg.mpr ((spec u).played.winProb_le_one S.corr_isProb)) (by positivity)

#print axioms original_score
#print axioms moved_score
end
end MIPStar.Connes.Phase3Weft
