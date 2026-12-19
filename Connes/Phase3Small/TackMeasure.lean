import Connes.Phase3Small.TackCheck

namespace MIPStar.Connes.Phase3Small.Tack
open Square Matrix AltPort Finset Weft Phase3Weft
open Win (sign)
noncomputable section
variable {n m l t d k : ℕ} {s : Layout n l t} {c : Board n m}
  {T : Rect d k} {ε : ℝ} (j : Job l m t)

def box (Q : Fin (m+t) → Obs k) (y : Fin m) : I → M k :=
  if y = j.column then read (Q (Fin.castAdd t y)) (Q (Fin.natAdd m j.source))
  else (Q (Fin.castAdd t y)).P

theorem total (Q : Fin (m+t) → Obs k) (y : Fin m) :
    ∑ b, (box j Q y b)ᵀᴴ * (box j Q y b)ᵀ = 1 := by
  unfold box
  split
  · exact full _ _
  · exact transpose_sum _

def game (g : s.Valid c) (u : Weft.Trial (s.board c) T ε) (ht : size T = 1) :
    QStrategy (Fin n) (Fin m) I I (Fin d) (Fin k) where
  ψ := Trit.vec T
  norm_ψ := Trit.normalized ht
  alice x := average (measurement _ (operator_sum g u.P (s.restore x)))
    (measurement _ (flipped_sum g u.P (s.restore x)))
  bob y := measurement _ (total j u.Q y)

theorem corr (g : s.Valid c) (u : Weft.Trial (s.board c) T ε)
    (ht : size T = 1) (x : Fin n) (y : Fin m) (a b : I) :
    (game j g u ht).corr x y a b =
      entry s u.P (s.restore x) a T (box j u.Q y b) :=
  half_probability _ _ _ _

theorem double (X Y : Rect d k) (Q R : Obs k) (f : Bits)
    (e : ∀ b b', sign b 0 = sign b' 0 → f b = f b') :
    (∑ b, if f b then 0 else (size (X*read Q R b)^2 + size (Y*read Q R b)^2)/2) =
    (∑ b, if f b then 0 else (size (X*Q.P b)^2 + size (Y*Q.P b)^2)/2) := by
  have y (f : Bool) (a b : ℝ) :
      (if f then 0 else (a+b)/2) = ((if f then 0 else a)+(if f then 0 else b))/2 := by
    cases f <;> simp
  simp_rw [y,← Finset.sum_div,Finset.sum_add_distrib,control Q R X f e,control Q R Y f e]

theorem unchanged (V : I → I → Bool)
    (z : (∀ a b, sign b 0 = true → V a b = true) ∨
      (∀ a b v, sign b 0 = sign v 0 → V a b = V a v))
    (P : Fin l → Obs d) (x : Fin l ⊕ Fin t) (Q : Fin (m+t) → Obs k) :
    (∑ a, ∑ b, if V a b then 0 else entry s P x a T (box j Q j.column b)) =
    (∑ a, ∑ b, if V a b then 0 else entry s P x a T ((Q (Fin.castAdd t j.column)).P b)) := by
  refine sum_congr rfl fun a _ => ?_
  simp only [box,if_true]
  rcases z with h|h
  · refine sum_congr rfl fun b _ => ?_
    cases e : sign b 0
    · rw [local_read _ _ b e]
    · simp only [h _ _ e,if_true]
  · exact double _ _ _ _ _ (h a)

#print axioms corr
#print axioms unchanged
end
end MIPStar.Connes.Phase3Small.Tack
