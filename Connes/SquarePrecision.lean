module

public import Connes.SquareThreshold

@[expose] public section
/-! RELATIVE §5. Transfer an arbitrary rectangular exclusion threshold,
without rounding. The same interface accommodates answer compression. -/
namespace MIPStar.Connes.Square

open Crown ThomGame.Analysis
noncomputable section

variable {d k m n r b w a : ℕ} {c : Board n m} {T : Rect d k} {C ε : ℝ}

theorem at_precision (s : Trial c T ε) (hp : CanRead c C) (hc : C ≤ 2^b)
    (ht : size T = 1) (hε : ε ≤ tiny (r+(b+13))) : Witness (tiny r) := by
  have u : 256*ε ≤ 1 := by
    rw [show (256:ℝ) = 2^8 by norm_num]
    exact (mul_le_mul_of_nonneg_left hε (by positivity)).trans
      ((tiny_mul (k := 0) (by omega)).trans (tiny_one 0))
  apply s.witness hp ht u (tiny_pos _).le
  have v := mul_le_mul hc hε s.pos (by positivity)
  apply (mul_le_mul_of_nonneg_left v (show (0:ℝ) ≤ 8192 by norm_num)).trans
  rw [← mul_assoc,show (8192:ℝ) = 2^13 by norm_num,← pow_add]
  exact tiny_mul (by omega)

theorem to_amplitude {x : ℝ} (hx : 0 ≤ x)
    (h : x^2 ≤ 2^w * tiny (a*2+w)) : x ≤ tiny a := by
  apply (sq_le_sq₀ hx (tiny_pos _).le).mp
  rw [tiny_pow]
  exact h.trans (tiny_mul (by omega))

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
