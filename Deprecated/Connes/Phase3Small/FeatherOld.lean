import Deprecated.Connes.Phase3Small.FeatherCheck

namespace MIPStar.Connes.Phase3Small.Feather
open Square Matrix Finset Weft AltPort
open Win (sign)
open Mux (Meter)
open Beam (Rates cost extra hitCost)
open Drift (ban mask mask_true same group zero)
open Tide (plain pick part_tag part_sign change_order)
noncomputable section
variable {n m l t d k : ℕ} {w : Mask} {r : w.p.Centers}
    {s : Relay l (m+t)} {u : Layout n l t} {c : Board n m}
    {T : Rect d k} {δ : ℝ}
    (D : Rates (w:=w) r (s.board (u.board c)) T δ)
    {L : ℕ}

include D
theorem agree (x : Fin l) (y : Fin (m+t)) (h : s.covers w (u.board c) x y) (a : I) :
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
  obtain ⟨_,v|⟨l,k,g,p⟩,_⟩ := h
  · exact False.elim (z v)
  have a₁ := D.agrees _ _ l _ _ g a
  have a₂ := D.agrees _ _ k _ _ p a
  exact (a₁.trans a₂.symm).mono (by push_cast; linarith)

theorem bound (x : Fin l) (y : Fin (m+t)) (h : s.covers w (u.board c) x y) (v : I) :
    let f := s.row x y
    let g := ban ((u.board c).check x y) f v
    size (((D.a (s.p.x x)).post f).P v*T*((D.b (s.p.y y)).post g).P true) ≤
      (cost (w:=w) r s x y : ℝ)/10*δ := by
  let f := s.row x y
  let g := ban ((u.board c).check x y) f v
  let B := D.b (s.p.y y)
  have k := h.1; have q := h.2.2
  have l : size (((D.a (s.p.pass x y)).post f).P v*T*(B.post g).P true) ≤
      (hitCost (w:=w) r (s.p.pass x y) (s.p.y y) : ℝ)/10*δ := by
    apply D.hit _ _ k
    intro i j hi hj
    obtain ⟨a,ha,ea⟩ := of_decide_eq_true hj
    exact Bool.eq_false_iff.mpr fun t => Bool.false_ne_true (ea.symm.trans (q a j i (hi.trans ha.symm) t))
  have p := (agree D x y h v).rproj ((B.post g).proj true)
  apply p.bound.trans
  unfold cost
  push_cast
  linarith only [l]

theorem unchanged (x : Fin l) (y : Fin (m+t)) (h : s.covers w (u.board c) x y) (q : cost (w:=w) r s x y ≤ 5*L) :
    (∑ a, ∑ b, if (u.board c).check x y a b then 0 else
      size ((D.a (s.p.x x)).P a*T*(D.b (s.p.y y)).P b)^2) ≤ ((L : ℝ)*δ)^2 := by
  apply (group _ _ _ _ (s.row x y)).trans
  have hc : (cost (w:=w) r s x y : ℝ) ≤ 5*L := by exact_mod_cast q
  refine le_trans (sum_le_sum (g:=fun _ => ((L:ℝ)/2*δ)^2) ?_) ?_
  · intro v _
    apply pow_le_pow_left₀ (rectHSNorm_nonneg _ _)
    exact (bound D x y h v).trans (by linarith only [mul_le_mul_of_nonneg_right hc D.nonneg])
  · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    exact le_of_eq (by ring)

#print axioms unchanged

end
end MIPStar.Connes.Phase3Small.Feather
