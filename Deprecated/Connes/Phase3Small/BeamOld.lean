import Connes.Phase3Small.BeamOld
import Deprecated.Connes.Phase3Small.BeamCosting

/-! Declarations formerly in `Connes.Phase3Small.BeamOld` that no main theorem uses. -/

namespace MIPStar.Connes.Phase3Small.Beam.Read
open Square Matrix Finset Weft AltPort
open Win (sign)
open Mux (Meter)
open Drift (ban mask mask_true same group zero)
open Tide (plain pick part_tag part_sign direct change_order)
noncomputable section
variable {n m l t d k : ℕ} {w : Mask} {r : w.p.Centers}
    {s : Relay l (m+t)} {u : Layout n l t} {c : Board n m}
    {T : Rect d k} {δ : ℝ}
    (D : Rates (w:=w) r (s.board (u.board c)) T δ)
    (h : s.Valid w (u.board c)) (ready : Checked (w:=w) r s u c)
    (valid : u.Valid c)

include D h
theorem agree (x : Fin l) (y : Fin (m+t)) (e : y ∈ (u.board c).choices x) (a : I) :
    let u := s.p.pass x y
    let f := s.row x y
    Square.Close ((extra (w:=w) r s x y : ℝ)/10*δ) (((D.a (s.p.x x)).post f).P a*T) (((D.a u).post f).P a*T) := by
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
      (cost (w:=w) r s x y : ℝ)/10*δ := by
  let f := s.row x y
  let g := ban ((u.board c).check x y) f v
  let B := D.b (s.p.y y)
  obtain ⟨k,_,q⟩ := h x y e
  have l : size (((D.a (s.p.pass x y)).post f).P v*T*(B.post g).P true) ≤
      (hitCost (w:=w) r (s.p.pass x y) (s.p.y y) : ℝ)/10*δ := by
    apply D.hit _ _ k
    intro i j hi hj
    obtain ⟨a,ha,ea⟩ := of_decide_eq_true hj
    exact Bool.eq_false_iff.mpr fun t => Bool.false_ne_true (ea.symm.trans (q a j i (hi.trans ha.symm) t))
  have p := (agree D h x y e v).rproj ((B.post g).proj true)
  apply p.bound.trans
  unfold cost
  push_cast
  linarith only [l]

theorem unchanged (x : Fin l) (y : Fin (m+t)) (e : y ∈ (u.board c).choices x) (q : Cheap (w:=w) r s x y) :
    (∑ a, ∑ b, if (u.board c).check x y a b then 0 else
      size ((D.a (s.p.x x)).P a*T*(D.b (s.p.y y)).P b)^2) ≤ (59000*δ)^2 := by
  apply (group _ _ _ _ (s.row x y)).trans
  rcases q with q|⟨p,q⟩
  · have hc : (cost (w:=w) r s x y : ℝ) ≤ 295000 := by exact_mod_cast q
    refine le_trans (sum_le_sum (g:=fun _ => (29500*δ)^2) ?_) ?_
    · intro v _
      apply pow_le_pow_left₀ (rectHSNorm_nonneg _ _)
      exact (bound D h x y e v).trans (by linarith only [mul_le_mul_of_nonneg_right hc D.nonneg])
    · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      linarith only [sq_nonneg δ]
  · have hc : (cost (w:=w) r s x y : ℝ) ≤ 415000 := by exact_mod_cast p
    refine le_trans (sum_le_sum (g:=fun v : I => if v.val < 2 then (41500*δ)^2 else 0) ?_) ?_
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
end MIPStar.Connes.Phase3Small.Beam.Read
