import Connes.FocusWitness

/-! FOCUS §5. Test every restricted sign using the loss of the
whole question pair on the original table. -/
namespace MIPStar.Connes.Square.Board
open Crown AltPort Matrix
noncomputable section
variable {n m b w r : ℕ} {C : ℝ} {c : Board n m}

def spec (c : Board n m) : FiniteSpec n m 4 4 (Fin n) (Fin m) :=
  ⟨Equiv.refl _,Equiv.refl _,c.samples,c.check⟩

theorem spec_game (c : Board n m) : c.spec.game = c.game := by
  unfold FiniteSpec.game
  rw [show c.spec.encode = id from rfl,List.map_id]
  rfl

theorem focus_score (hp : Focused c C) (hc : 64/31*C ≤ 2^b)
    (hb : 11 ≤ b) (hw : c.samples.length ≤ 2^w)
    (g : ¬ Witness (tiny r)) : c.game.qValue ≤ 1 - tiny ((r+b+1)*2+w) := by
  rw [← c.spec_game]
  apply c.spec.played.qValue_le (sub_nonneg.mpr (tiny_one _))
  intro ι κ _ _ _ _ S
  by_contra! h
  obtain ⟨d,k,_,_,T,P,Q,ht,hp',hq,e⟩ := Dilate.rectangular S
  let a := r+b+1
  apply g
  apply focused_at (ε := 2*tiny a) (T := T) _ hp hc hb ht
  · rw [show (2:ℝ) = 2^1 by norm_num]
    exact tiny_mul (by omega)
  refine ⟨fun x => ⟨P x,hp' x⟩,fun y => ⟨Q y,hq y⟩,by have := tiny_pos a; positivity,?_⟩
  intro x y u s f mask _ pass
  rw [mul_div_cancel_left₀ _ (by norm_num)]
  apply restricted _ (tiny_pos a).le _ _ _ pass
  exact Energy.from_table c.spec S.corr_isProb ((c.sampled x y).mpr u)
    hw (sub_le_comm.mp h.le) (e x y)

#print axioms focus_score
end
end MIPStar.Connes.Square.Board
