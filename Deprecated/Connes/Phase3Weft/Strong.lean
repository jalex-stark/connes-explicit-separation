import Connes.Phase3Weft.Strong
import Deprecated.Connes.Phase3Gap.TightForces
import Deprecated.Connes.Phase3Weft.Scoring

/-! Declarations formerly in `Connes.Phase3Weft.Strong` that no main theorem uses. -/

/-! Sum the two pin tests and the box test before converting the
commuting exclusion into a score bound. -/
namespace MIPStar.Connes.Phase3Weft
open Square Weft Crown AltPort Finset Matrix
noncomputable section
variable {n m l t d k r b w : ℕ} {T : Rect d k} {ε : ℝ}
  {s : Layout n l t} {c : Board n m}
  {u : Weft.Trial (s.board c) T ε} {p : Corr (Fin l) (Fin (m+t)) I I}
set_option maxHeartbeats 1800000

theorem strong_score (g : s.Valid c) (read : Reading c b)
    (pos : 0 < (s.board c).samples.length)
    (hw : 8*(s.board c).samples.length ≤ 3*2^w)
    (deny : ¬ Witness (tiny r)) :
    (s.board c).game.qValue ≤ 1 - tiny ((r+b+1)*2+w) := by
  apply (s.board c).played.qValue_le (sub_nonneg.mpr (tiny_one _))
  intro ι κ _ _ _ _ S
  by_contra! h
  obtain ⟨d,k,_,_,T,P,Q,ht,hP,hQ,e⟩ := Dilate.rectangular S
  let a := r+b+1
  let j := unrestricted (s.board c) (fun x => ⟨P x,hP x⟩) (fun y => ⟨Q y,hQ y⟩) T
  have hr : Realizes j S.corr := e
  have limit : 8*bill (s.board c) S.corr ≤ 3*(tiny a)^2 := by
    rw [bill_eq S.corr_isProb pos,← mul_assoc,tiny_pow]
    have hw' : (8:ℝ)*(s.board c).samples.length ≤ 3*2^w := by exact_mod_cast hw
    have hs := mul_le_mul hw' (sub_le_comm.mp h.le)
      (sub_nonneg.mpr ((s.board c).played.winProb_le_one S.corr_isProb)) (by positivity)
    refine hs.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (tiny_mul (by omega)) (by norm_num)
  obtain ⟨_,_,_,w,⟨q⟩⟩ := paid_recover g S.corr_isProb hr ht (tiny_pos a).le limit
  apply deny
  apply read q w
  rw [← mul_assoc,← pow_succ]
  exact tiny_mul (by omega)

end
end MIPStar.Connes.Phase3Weft
