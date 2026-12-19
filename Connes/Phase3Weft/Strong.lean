import Connes.Phase3Weft.Billed

/-! Sum the two pin tests and the box test before converting the
commuting exclusion into a score bound. -/
namespace MIPStar.Connes.Phase3Weft
open Square Weft Crown AltPort Finset Matrix
noncomputable section
variable {n m l t d k r b w : ℕ} {T : Rect d k} {ε : ℝ}
  {s : Layout n l t} {c : Board n m}
  {u : Weft.Trial (s.board c) T ε} {p : Corr (Fin l) (Fin (m+t)) I I}
set_option maxHeartbeats 1800000

theorem same_answer (hr : Realizes u p) (x : Fin l) (y : Fin m)
    (h : y ∈ c.choices (s.origin x)) :
    (∑ a, ∑ b, if c.check (s.origin x) y a b then 0 else
      entry s u.P (.inl x) a T ((u.Q (Fin.castAdd t y)).P b)) =
    missProb (s.board c).played p x (Fin.castAdd t y) := by
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  have ht := s.known c x y h
  have e := (s.board c).win_iff x (Fin.castAdd t y) a b
  rw [s.compare c _ y h] at e
  simp only [e,ht,true_and]
  split
  · rfl
  · let z := size ((u.P x).P a*T*(u.Q (Fin.castAdd t y)).P b)
    change (z^2+z^2)/2 = _
    rw [show (z^2+z^2)/2 = z^2 by ring]
    exact hr _ _ _ _

theorem paid_payload (g : s.Valid c) (hp : p.IsProb) (hr : Realizes u p)
    (x : Fin l ⊕ Fin t) (y : Fin m) (h : y ∈ c.choices (s.source x)) :
    3*(∑ a, ∑ b, if c.check (s.source x) y a b then 0 else
      entry s u.P x a T ((u.Q (Fin.castAdd t y)).P b)) ≤ 8*bill (s.board c) p := by
  cases x with
  | inr i => exact paid_row g hp hr i y
  | inl x =>
    change 3*(∑ a, ∑ b, if c.check (s.origin x) y a b then 0 else
      entry s u.P (.inl x) a T ((u.Q (Fin.castAdd t y)).P b)) ≤ _
    rw [same_answer hr _ _ h]
    have q := bill_le hp (s.known c x y h)
    linarith only [q,bill_nonneg (s.board c) hp]

theorem paid_recover (g : s.Valid c) (hp : p.IsProb) (hr : Realizes u p)
    (ht : size T = 1) {η : ℝ} (hη : 0 ≤ η) (limit : 8*bill (s.board c) p ≤ 3*η^2) :
    ∃ (D K : ℕ) (Y : Rect D K), size Y = 1 ∧ Nonempty (Attempt c Y (2*η)) := by
  obtain ⟨D,K,_,_,Y,P,Q,e,hP,hQ,f⟩ := Dilate.rectangular (balanced g u ht)
  refine ⟨D,K,Y,e,⟨⟨fun x => ⟨P x,hP x⟩,fun y => ⟨Q y,hQ y⟩,by positivity,?_⟩⟩⟩
  intro x y h a b mask _ good
  rw [mul_div_cancel_left₀ _ (by norm_num)]
  apply Square.restricted _ hη a b mask good
  have q := paid_payload g hp hr (s.restore x) y (by rw [g.covers]; exact h)
  rw [g.covers] at q
  have bound : (∑ a, ∑ b, if c.check x y a b then 0 else
      entry s u.P (s.restore x) a T ((u.Q (Fin.castAdd t y)).P b)) ≤ η^2 := by
    linarith only [q,limit]
  unfold Energy.Budget
  change (∑ i, ∑ j, if c.check x y i j then 0 else size (P x i*Y*Q y j)^2) ≤ _
  apply le_trans _ bound
  apply le_of_eq
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split
  · rfl
  · exact (f x y i j).trans (balanced_corr g u ht x y i j)

def unrestricted (c : Play n m) (P : Fin n → Obs d) (Q : Fin m → Obs k) (T : Rect d k) :
    Weft.Trial c T (32*size T) where
  P := P
  Q := Q
  pos := mul_nonneg (by norm_num) (rectHSNorm_nonneg _ _)
  test x y _ a b _ := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have h : Square.Close (size T) T 0 := by rw [Square.Close,sub_zero]
    have z := (h.lproj ((P x).proj a)).rproj ((Q y).proj b)
    simpa only [Square.Close,Matrix.mul_zero,Matrix.zero_mul,sub_zero] using z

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

#print axioms paid_recover
#print axioms strong_score
end
end MIPStar.Connes.Phase3Weft
