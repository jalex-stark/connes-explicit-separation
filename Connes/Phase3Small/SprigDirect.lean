import Connes.Phase3Small.SprigCheck

namespace MIPStar.Connes.Phase3Small.Sprig
open Square Matrix Finset Weft Phase3Weft AltPort
open Win (sign)
open Harbor (Rates alice bob hitCost)
open Tide (plain)
open Mux (Meter)
noncomputable section
variable {n m l t d k : ℕ} {w : Mask} {τ : Bool} {r : w.p.Centers}
  {s : Relay l (m+t)} {u : Layout n l t} {c : Board n m} {j : Job l m t}
  {T : Rect d k} {δ : ℝ}
  (D : Rates (w:=w) τ r (s.board (u.board c)) T δ)

theorem post (A : Meter I d) (a : I) : (A.post id).P a = A.P a := by
  simp [Meter.post,Meter.bunch]

theorem direct (x : Fin l) (V : I → I → Bool) (e : Direct (w:=w) τ r s u c j x V)
    (P : Fin l → Obs d) (hp : P x = alice D x) :
    (∑ a, ∑ b, if V a b then 0 else
      entry u P (.inl x) a T ((plain (D.b j.sample)).P b)) ≤ (400000*δ)^2 := by
  have f (a b : I) : (if V a b then 0 else
      entry u P (.inl x) a T ((plain (D.b j.sample)).P b)) ≤ (100000*δ)^2 := by
    cases h : V a b
    · have z := D.hit _ _ e.1 id id a b (by
        rintro i r rfl rfl
        exact Bool.eq_false_iff.mpr fun v => Bool.false_ne_true (h.symm.trans (e.2.2 _ _ v)))
      rw [post,post] at z
      have m : (hitCost (w:=w) τ r (s.p.x x) j.sample : ℝ) ≤ 1000000 := by exact_mod_cast e.2.1
      have v := pow_le_pow_left₀ (rectHSNorm_nonneg _ _)
        (z.trans (show _ ≤ 100000*δ by linarith only [mul_le_mul_of_nonneg_right m D.nonneg])) 2
      simp only [Bool.false_eq_true,if_false,entry,operator,flipped,Sum.elim_inl,hp,alice,plain]
      linarith only [v]
    · exact sq_nonneg _
  apply (sum_le_sum (s:=univ) fun a _ => sum_le_sum (s:=univ) fun b _ => f a b).trans
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  exact le_of_eq (by ring)

#print axioms direct
end
end MIPStar.Connes.Phase3Small.Sprig
