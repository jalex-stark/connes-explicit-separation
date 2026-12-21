import Connes.SquarePrecision
import Deprecated.Connes.SquareThreshold

/-! Declarations formerly in `Connes.SquarePrecision` that no main theorem uses. -/

/-! RELATIVE §5. Transfer an arbitrary rectangular exclusion threshold,
without rounding. The same interface accommodates answer compression. -/
namespace MIPStar.Connes.Square

open Crown AltPort
noncomputable section

variable {d k m n r b w a : ℕ} {c : Board n m} {T : Rect d k} {C ε : ℝ}

theorem Board.precise (hp : CanRead c C) (hc : C ≤ 2^b) (hw : c.samples.length ≤ 2^w)
    (g : ¬ Witness (tiny r)) : c.game.qValue ≤ 1 - tiny (Board.lossBits r b w) := by
  apply c.played.qValue_le (sub_nonneg.mpr (tiny_one _))
  intro ι κ _ _ _ _ S
  by_contra! h
  obtain ⟨d,k,_,_,T,P,Q,ht,hp',hq,e⟩ := Dilate.rectangular S
  let a := r+(b+13)+5
  have v : Board.lossBits r b w = a*2+w := by unfold Board.lossBits a; omega
  rw [v] at h
  apply g
  apply at_precision (ε := 32*tiny a) (T := T) _ hp hc ht
  · rw [show (32:ℝ) = 2^5 by norm_num]
    exact tiny_mul (by omega)
  refine ⟨fun x => ⟨P x,hp' x⟩,fun y => ⟨Q y,hq y⟩,
    mul_nonneg (by norm_num) (tiny_pos _).le,?_⟩
  intro x y f i j z
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply to_amplitude (w := w) (rectHSNorm_nonneg _ _)
  apply (e x y i j).le.trans
  apply (Board.one_event S.corr_isProb x y f i j z).trans
  refine mul_le_mul ?_ (sub_le_comm.mp h.le)
    (sub_nonneg.mpr (c.played.winProb_le_one S.corr_isProb)) (by positivity)
  rw [Board.total]
  exact_mod_cast hw

#print axioms Board.precise

end
end MIPStar.Connes.Square
