import Connes.Phase3Small.TackSignal

namespace MIPStar.Connes.Phase3Small.Tack
open Square Matrix AltPort Finset Weft Phase3Weft
open Win (sign)
open Harbor (Rates alice bob)
open Fern (Seed)
open Dock (Aim seen)
noncomputable section
variable {n m l t d k : ℕ} {w : Mask} {τ : Bool} {r : w.p.Centers}
    {s : Relay l (m+t)} {u : Layout n l t} {c : Board n m}
    {a₀ : Aim l m t} {j : Job l m t} {Z : Fin t → Seed m t} {L : ℕ}
    {T : Rect d k} {δ : ℝ}
    (D : Rates (w:=w) τ r (s.board (u.board c)) T δ)
    (ready : Ready (w:=w) τ r s u c a₀ j Z L)
set_option maxHeartbeats 1800000

theorem right {X : Rect d k} {a : ℝ} (Q R : Obs k) (b : I) (h : size X ≤ a) :
    size (X*read Q R b) ≤ a := by
  have g : Square.Close a X 0 := by rwa [Square.Close,sub_zero]
  have f := (g.rproj (part_proj Q 0 (sign b 0))).rproj
    (part_proj (choose Q R (sign b 0)) 1 (sign b 1))
  simpa only [read,Square.Close,Matrix.zero_mul,sub_zero,Matrix.mul_assoc] using f

theorem left (P : Obs d) (a : I) (Y : Rect d k) {b : ℝ}
    (g : size (part P 1 (sign a 1)*Y) ≤ b) : size (P.P a*Y) ≤ b := by
  have h := restrict_factor g (P.proj a)
  rw [← Matrix.mul_assoc,part,Obs.pick,P.at_left] at h
  simpa only [beq_self_eq_true,bit,if_true,one_smul] using h

theorem fresh (P W : Obs d) (Q R : Obs k) (i : J) (a b : I)
    (h : size (part P 1 (sign a 1)*T*read Q R b) ≤ 75000*δ)
    (z : size (comm P W 1 i T) ≤ 53000*δ) :
    (size (part W i (sign a i)*part P 1 (sign a 1)*T*read Q R b)^2 +
     size (part P 1 (sign a 1)*part W i (sign a i)*T*read Q R b)^2)/2 ≤ (128000*δ)^2 := by
  have f := restrict_factor h (part_proj W i (sign a i))
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc] at f
  have g := right Q R b z
  rw [← separate P W 1 i (sign a 1) (sign a i) T] at g
  have y := (Square.Close.symm g).bound.trans (add_le_add_left f _)
  apply le_trans (div_le_div_of_nonneg_right
    (add_le_add (pow_le_pow_left₀ (rectHSNorm_nonneg _ _) f 2)
      (pow_le_pow_left₀ (rectHSNorm_nonneg _ _) y 2)) (by norm_num : (0:ℝ) ≤ 2))
  linarith only [sq_nonneg δ]

include ready
theorem cell (x : Fin l ⊕ Fin t) (e : Exception j x) (a b : I)
    (z : sign a 1 = !sign b 1) :
    entry u (seen D a₀) x a T (box j (bob D) j.column b) ≤ (128000*δ)^2 := by
  have h := pass D ready b
  rw [← z] at h
  rcases e with rfl|rfl
  · rw [Matrix.mul_assoc] at h
    have q := left _ _ _ h
    rw [← Matrix.mul_assoc] at q
    simp only [entry,operator,flipped,Sum.elim_inl]
    linarith only [pow_le_pow_left₀ (rectHSNorm_nonneg _ _) q 2,sq_nonneg δ]
  · have k := spin D ready
    have cor := ready.2.2.2.2.1
    simp only [entry,operator,flipped,Sum.elim_inr,step,readBit,cor.2.1,cor.2.2.1,box,if_true] at k h ⊢
    exact fresh _ _ _ _ _ _ _ h k

theorem signal_loss (x : Fin l ⊕ Fin t) (e : Exception j x) (V : I → I → Bool)
    (z : ∀ a b, V a b = false → sign a 1 = !sign b 1) :
    (∑ a, ∑ b, if V a b then 0 else
      entry u (seen D a₀) x a T (box j (bob D) j.column b)) ≤ ((L:ℝ)*δ)^2 := by
  have f (a b : I) : (if V a b then 0 else
      entry u (seen D a₀) x a T (box j (bob D) j.column b)) ≤ (128000*δ)^2 := by
    cases h : V a b
    · exact cell D ready x e a b (z _ _ h)
    · exact sq_nonneg _
  refine (sum_le_sum (s:=univ) fun a _ => sum_le_sum (s:=univ) fun b _ => f a b).trans ?_
  have p := D.nonneg
  have y : (580000:ℝ) ≤ L := by exact_mod_cast ready.2.2.2.2.2
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  linarith only [pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right y p) 2,sq_nonneg δ]

#print axioms signal_loss
end
end MIPStar.Connes.Phase3Small.Tack
