import Connes.Phase3Small.DriftCuts
namespace MIPStar.Connes.Phase3Small.Drift
open Square Matrix Finset Weft AltPort Mux
noncomputable section
variable {l t d k : ℕ} {w : Mask} {r : w.p.Centers}
    {s : Relay l t} {o : Play l t} {T : Rect d k} {δ : ℝ}
    (D : Coast.Rates (w:=w) r (s.board o) T δ)
    (h : s.Valid w o) (paid : Coast.Paid (w:=w) r s o 600000)
    (chk : Checked (w:=w) r s o)

theorem zero (A : Meter I d) (f : I → I) (v : I) (q : ∀ a, (f a).val < 2)
    (hv : ¬ v.val < 2) : (A.post f).P v = 0 := by
  change A.bunch f v = _
  simp only [Meter.bunch,show ∀ i, f i ≠ v from fun i e => hv (e ▸ q i),if_false,sum_const_zero]

include h paid chk
theorem unchanged (x : Fin l) (y : Fin t) (e : y ∈ o.choices x) :
    (∑ a, ∑ b, if o.check x y a b then 0 else
      size ((D.a (s.p.x x)).P a*T*(D.b (s.p.y y)).P b)^2) ≤ (87000*δ)^2 := by
  have q : Cheap (w:=w) r s x y := of_decide_eq_true (List.all_eq_true.mp (chk x) y e)
  apply (group _ _ _ _ (s.row x y)).trans
  rcases q with q|q
  · have hc : (Coast.cost (w:=w) r s x y : ℝ) ≤ 430000 := by exact_mod_cast q
    refine le_trans (sum_le_sum (g:=fun _ => (43000*δ)^2) ?_) ?_
    · intro v _
      apply pow_le_pow_left₀ (rectHSNorm_nonneg _ _)
      exact (bound D h x y e v).trans (by linarith only [mul_le_mul_of_nonneg_right hc D.nonneg])
    · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      linarith only [sq_nonneg δ]
  · have hc : (Coast.cost (w:=w) r s x y : ℝ) ≤ 600000 := by exact_mod_cast paid x y e
    refine le_trans (sum_le_sum (g:=fun v : I => if v.val < 2 then (60000*δ)^2 else 0) ?_) ?_
    · intro v _
      dsimp only
      split
      · apply pow_le_pow_left₀ (rectHSNorm_nonneg _ _)
        exact (bound D h x y e v).trans (by linarith only [mul_le_mul_of_nonneg_right hc D.nonneg])
      · rename_i hv
        rw [zero _ _ _ q hv,Matrix.zero_mul,Matrix.zero_mul,size,rectHSNorm_zero]
        norm_num
    · rw [← sum_filter,sum_const,show (univ.filter (fun v : I => v.val < 2)).card = 2 by decide,
        nsmul_eq_mul,Nat.cast_ofNat]
      linarith only [sq_nonneg δ]

#print axioms unchanged
end
end MIPStar.Connes.Phase3Small.Drift
