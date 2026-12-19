import Connes.Phase3Gap.PointTransport
import Connes.Phase3Weft.Specialize

/-! Use the same energy extraction with the direct four-generator
endpoint. All tests and sample counts are inherited from the tables. -/
namespace MIPStar.Connes.Phase3Weft
open Square Weft Crown AltPort Finset Phase3Gap Tradeoff
noncomputable section
variable {n m l t d k r w : ℕ} {C : ℝ} {s : Layout n l t} {c : Board n m}
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem point_exact_original (read : Point.Reading c C) (hC : 0 < C)
    (cost : 4*C^2*c.samples.length ≤ 2^w)
    (deny : ¬ Point.Witness (tiny r)) : c.game.qValue ≤ 1 - tiny (2*r+w) := by
  rw [← c.spec_game]
  apply c.spec.played.qValue_le (sub_nonneg.mpr (tiny_one _))
  intro ι κ _ _ _ _ S
  by_contra! h
  obtain ⟨d,k,_,_,T,P,Q,ht,hP,hQ,e⟩ := Dilate.rectangular S
  let θ := tiny r/(2*C)
  have hθ : 0 < θ := by unfold θ; have := tiny_pos r; positivity
  apply deny
  apply read (η:=2*θ) (Y:=T) _ ht
  · unfold θ
    exact le_of_eq (by field_simp)
  refine ⟨fun x => ⟨P x,hP x⟩,fun y => ⟨Q y,hQ y⟩,by positivity,?_⟩
  intro x y hxy a b mask _ good
  rw [mul_div_cancel_left₀ _ (by norm_num)]
  apply restricted _ hθ.le _ _ _ good
  have chosen : (x,y) ∈ c.spec.pairs := (c.sampled x y).mpr hxy
  have paid := (Energy.charged c.spec S.corr_isProb chosen).trans
    (mul_le_mul_of_nonneg_left (sub_le_comm.mp h.le) (by positivity))
  have spent : missProb c.spec.played S.corr (c.spec.x x) (c.spec.y y) ≤ θ^2 := by
    simpa only [one_mul] using
      scale_charge (A:=1) (B:=1) (N:=c.samples.length) (w:=w) (r:=r)
      hC (by norm_num) (by simpa only [one_mul] using cost) paid
  unfold Energy.Budget
  apply le_trans _ spent
  refine le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
  simp only [FiniteSpec.win,chosen,true_and]
  rw [show c.spec.test x y i j = c.check x y i j from rfl]
  split
  · rfl
  · exact e x y i j

theorem point_exact_moved (g : s.Valid c) (read : Point.Reading c C) (hC : 0 < C)
    (pos : 0 < (s.board c).samples.length)
    (cost : 32*C^2*(s.board c).samples.length ≤ 3*2^w)
    (deny : ¬ Point.Witness (tiny r)) :
    (s.board c).game.qValue ≤ 1 - tiny (2*r+w) := by
  apply (s.board c).played.qValue_le (sub_nonneg.mpr (tiny_one _))
  intro ι κ _ _ _ _ S
  by_contra! h
  obtain ⟨d,k,_,_,T,P,Q,ht,hP,hQ,e⟩ := Dilate.rectangular S
  let j := unrestricted (s.board c) (fun x => ⟨P x,hP x⟩) (fun y => ⟨Q y,hQ y⟩) T
  have hr : Realizes j S.corr := e
  let θ := tiny r/(2*C)
  have hθ : 0 < θ := by unfold θ; have := tiny_pos r; positivity
  have limit : 8*bill (s.board c) S.corr ≤ 3*θ^2 := by
    apply scale_charge (w:=w) (N:=(s.board c).samples.length) hC (by norm_num)
    · linarith only [cost]
    · rw [bill_eq S.corr_isProb pos]
      exact mul_le_mul_of_nonneg_left (sub_le_comm.mp h.le) (by positivity)
  obtain ⟨_,_,_,v,⟨q⟩⟩ := paid_recover g S.corr_isProb hr ht hθ.le limit
  apply deny
  apply read q v
  unfold θ
  exact le_of_eq (by field_simp)

theorem point_original_at {N : ℕ} (mass : c.samples.length = N) (co : c.game.coValue = 1)
    (read : Point.Reading c C) (hC : 0 < C)
    (cost : 4*C^2*N ≤ 2^w) (deny : ¬ Point.Witness (tiny r)) :
    Result c.game n m N (2*r+w) :=
  original_result mass co (point_exact_original read hC (by rw [mass]; exact cost) deny)

theorem point_moved_at {N : ℕ} (g : s.Valid c) (mass : (s.board c).samples.length = N)
    (perf : Weft.Perfect (s.board c)) (read : Point.Reading c C) (hC : 0 < C) (pos : 0 < N)
    (cost : 32*C^2*N ≤ 3*2^w) (deny : ¬ Point.Witness (tiny r)) :
    Result (s.board c).game l (m+t) N (2*r+w) :=
  moved_result mass pos perf
    (point_exact_moved g read hC (by rw [mass]; exact pos) (by rw [mass]; exact cost) deny)

theorem point_fold_at (read : Point.Reading Fold65.table C) (hC : 0 < C)
    (h : 4*C^2*238 ≤ 2^w) (deny : ¬ Point.Witness (tiny r)) :
    Result Fold65.table.game 65 45 238 (2*r+w) :=
  point_original_at Fold65.mass Fold65.commuting read hC (by norm_num; exact h) deny

theorem point_braid_at (read : Point.Reading Braid.Frame.table C) (hC : 0 < C)
    (h : 4*C^2*165 ≤ 2^w) (deny : ¬ Point.Witness (tiny r)) :
    Result Braid.Frame.table.game 51 31 165 (2*r+w) :=
  point_original_at Braid.Frame.mass Braid.Frame.commuting read hC (by norm_num; exact h) deny

theorem point_saber_at (read : Point.Reading Saber.table C) (hC : 0 < C)
    (h : 4*C^2*158 ≤ 2^w) (deny : ¬ Point.Witness (tiny r)) :
    Result Saber.table.game 50 29 158 (2*r+w) :=
  point_original_at Saber.mass Saber.commuting read hC (by norm_num; exact h) deny

theorem point_equal_at (read : Point.Reading Braid.Frame.table C) (hC : 0 < C)
    (h : 32*C^2*164 ≤ 3*2^w) (deny : ¬ Point.Witness (tiny r)) :
    Result Weft.Equal.board.game 41 41 164 (2*r+w) :=
  point_moved_at Weft.Equal.valid equal_count Weft.Equal.perfect read hC (by decide)
    (by norm_num; exact h) deny

theorem point_smallerLeft_at (read : Point.Reading Saber.table C) (hC : 0 < C)
    (h : 32*C^2*157 ≤ 3*2^w) (deny : ¬ Point.Witness (tiny r)) :
    Result Saber39x40.board.game 39 40 157 (2*r+w) :=
  point_moved_at Saber39x40.valid left_count left_perfect read hC (by decide)
    (by norm_num; exact h) deny

theorem point_smallerRight_at (read : Point.Reading Saber.table C) (hC : 0 < C)
    (h : 32*C^2*157 ≤ 3*2^w) (deny : ¬ Point.Witness (tiny r)) :
    Result Saber.Balance.board.game 40 39 157 (2*r+w) :=
  point_moved_at Saber.Balance.valid right_count Saber.Balance.perfect read hC (by decide)
    (by norm_num; exact h) deny

#print axioms point_fold_at
#print axioms point_braid_at
#print axioms point_saber_at
#print axioms point_equal_at
#print axioms point_smallerLeft_at
#print axioms point_smallerRight_at
end
end MIPStar.Connes.Phase3Weft
