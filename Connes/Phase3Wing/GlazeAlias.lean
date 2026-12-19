import Connes.Phase3Wing.GlazeGroup

namespace MIPStar.Connes.Phase3Wing.Glaze
open Square Matrix Finset Weft AltPort Phase3Small
open Win (sign)
open Mux (Meter)
open Drift (ban mask mask_true same group zero)
open Tide (plain pick part_tag part_sign direct change_order)
noncomputable section
variable {n m l t d k : ℕ} {w : Mask} {R : Ticket}
    {s : Relay l (m+t)} {u : Layout n l t} {c : Board n m}
    {T : Rect d k} {δ : ℝ}
    (D : Desk w R (s.board (u.board c)) T δ)
    (h : s.Valid w (u.board c)) (ready : Checked R s u c)
    (valid : u.Valid c)

def alice (x : Fin l) : Obs d := plain (D.a (s.p.x x))
def bob (y : Fin (m+t)) : Obs k := plain (D.b (s.p.y y))

include D h
theorem agree (x : Fin l) (y : Fin (m+t)) (e : y ∈ (u.board c).choices x) (a : I) :
    let u := s.p.pass x y
    let f := s.row x y
    Square.Close ((extra R s x y : ℝ)/10*δ) (((D.a (s.p.x x)).post f).P a*T) (((D.a u).post f).P a*T) := by
  dsimp only
  unfold extra
  split
  · rename_i z
    rw [z,Nat.cast_zero,zero_div,zero_mul]
    exact Square.Close.refl _
  rename_i z
  obtain ⟨_,v|⟨l,k,g,p⟩,_⟩ := h x y e
  · exact False.elim (z v)
  have a₁ := D.agrees _ _ l _ _ g a
  have a₂ := D.agrees _ _ k _ _ p a
  exact (a₁.trans a₂.symm).mono (by push_cast; linarith)

theorem bound (x : Fin l) (y : Fin (m+t)) (e : y ∈ (u.board c).choices x) (v : I) :
    let f := s.row x y
    let g := ban ((u.board c).check x y) f v
    size (((D.a (s.p.x x)).post f).P v*T*((D.b (s.p.y y)).post g).P true) ≤
      (single R s x y : ℝ)/10*δ := by
  let f := s.row x y
  let g := ban ((u.board c).check x y) f v
  let B := D.b (s.p.y y)
  obtain ⟨k,_,q⟩ := h x y e
  have l : size (((D.a (s.p.pass x y)).post f).P v*T*(B.post g).P true) ≤
      (R.hitCost (s.p.pass x y) (s.p.y y) : ℝ)/10*δ := by
    apply D.hit _ _ k
    intro i j hi hj
    obtain ⟨a,ha,ea⟩ := of_decide_eq_true hj
    exact Bool.eq_false_iff.mpr fun t => Bool.false_ne_true (ea.symm.trans (q a j i (hi.trans ha.symm) t))
  have p := (agree D h x y e v).rproj ((B.post g).proj true)
  apply p.bound.trans
  unfold single
  push_cast
  linarith only [l]

theorem alias_bound (x : Fin l) (y : Fin (m+t)) (e : y ∈ (u.board c).choices x)
    (q : ∀ a, (s.row x y a).val < 2) :
    let f := fun i => decide (s.row x y i = 0)
    let g := ban ((u.board c).check x y) f
    size (band ((D.a (s.p.x x)).post f) ((D.b (s.p.y y)).post (g true))
      ((D.b (s.p.y y)).post (g false)) T) ≤ (pair R s x y : ℝ)/10*δ := by
  let f := fun i => decide (s.row x y i = 0)
  let g := ban ((u.board c).check x y) f
  let B := D.b (s.p.y y)
  obtain ⟨k,_,z⟩ := h x y e
  have marks (A : Meter I d) : (A.post f).P true = (A.post (s.row x y)).P 0 := by
    simp [Meter.post,Meter.bunch,f]
  have w' (a i : I) (l : f a = f i) : s.row x y i = s.row x y a := by
    simp only [f,decide_eq_decide] at l
    exact (show ∀ a i : I, a.val < 2 → i.val < 2 → (a = 0 ↔ i = 0) → i = a by decide)
      _ _ (q a) (q i) l
  have l : size (band ((D.a (s.p.pass x y)).post f) (B.post (g true)) (B.post (g false)) T) ≤
      (R.jointCost (s.p.pass x y) (s.p.y y) : ℝ)/10*δ := by
    apply D.joint _ _ k
    intro i j hj
    obtain ⟨a,ha,ea⟩ := of_decide_eq_true hj
    exact Bool.eq_false_iff.mpr fun t => Bool.false_ne_true (ea.symm.trans (z a j i (w' a i ha) t))
  have p := change_bit ((D.a (s.p.x x)).post f) ((D.a (s.p.pass x y)).post f)
    B (g true) (g false) (θ:=(extra R s x y : ℝ)/10*δ) (T:=T)
    (by rw [marks,marks]; exact agree D h x y e 0)
  apply p.bound.trans
  unfold pair
  push_cast
  linarith only [l]

theorem unchanged (x : Fin l) (y : Fin (m+t)) (e : y ∈ (u.board c).choices x)
    (q : Cheap R s x y ((u.board c).check x y)) :
    (∑ a, ∑ b, if (u.board c).check x y a b then 0 else
      size ((D.a (s.p.x x)).P a*T*(D.b (s.p.y y)).P b)^2) ≤ (51000*δ)^2 := by
  rcases q with q|⟨p,q⟩|⟨v,p,j,z⟩
  · apply (group _ _ _ _ (s.row x y)).trans
    have hc : (single R s x y : ℝ) ≤ 255000 := by exact_mod_cast q
    refine le_trans (sum_le_sum (g:=fun _ => (25500*δ)^2) ?_) ?_
    · intro v _
      apply pow_le_pow_left₀ (rectHSNorm_nonneg _ _)
      exact (bound D h x y e v).trans (by linarith only [mul_le_mul_of_nonneg_right hc D.nonneg])
    · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      linarith only [sq_nonneg δ]
  · have hc : (pair R s x y : ℝ) ≤ 510000 := by exact_mod_cast p
    apply (grouped _ _ _ _ (fun i => decide (s.row x y i = 0))).trans
    apply pow_le_pow_left₀ (rectHSNorm_nonneg _ _)
    exact (alias_bound D h x y e q).trans (by linarith only [mul_le_mul_of_nonneg_right hc D.nonneg])
  · have hc : (R.jointCost (s.p.x x) (s.p.y y) : ℝ) ≤ 510000 := by exact_mod_cast p
    obtain ⟨k,l⟩ := direct h x y e v
    apply (grouped _ _ _ _ (fun a => sign a j)).trans
    apply pow_le_pow_left₀ (rectHSNorm_nonneg _ _)
    refine le_trans (D.joint _ _ k _ _ ?_) ?_
    · intro a b hb
      obtain ⟨i,hi,ei⟩ := of_decide_eq_true hb
      exact Bool.eq_false_iff.mpr fun t => Bool.false_ne_true (ei.symm.trans ((z i a b hi).trans (l _ _ t)))
    · linarith only [mul_le_mul_of_nonneg_right hc D.nonneg]

#print axioms unchanged
end
end MIPStar.Connes.Phase3Wing.Glaze
