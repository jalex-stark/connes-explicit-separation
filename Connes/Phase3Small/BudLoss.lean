import Connes.Phase3Small.BudTurn

namespace MIPStar.Connes.Phase3Small.Bud
open Sprig (read control mass Test)
open Square Matrix Weft Phase3Weft AltPort Finset
open Win (sign)
noncomputable section
variable {n l t d k : ℕ} {s : Layout n l t} {T : Rect d k} {δ : ℝ} {ℓ : Bool} {Q R : Obs k}
set_option maxHeartbeats 2000000

theorem charge (ℓ : Bool) :
    (∑ b : I, (rate ℓ (sign b 0)*δ)^2) = 37064000000 * δ^2 := by
  have e : ∀ ℓ : Bool, (univ.filter (fun b : I => sign b 0 = ℓ)).card = 2 := by decide
  have r (b : I) : (rate ℓ (sign b 0)*δ)^2 =
      (if sign b 0 = ℓ then (24000*δ)^2-(134000*δ)^2 else 0) + (134000*δ)^2 := by
    unfold rate
    split <;> ring
  simp_rw [r]
  rw [sum_add_distrib,← Finset.sum_filter,sum_const,sum_const,e,card_univ,Fintype.card_fin,
    nsmul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,Nat.cast_ofNat]
  ring

def Signal (P : Obs d) (i : J) (Q R : Obs k) (ℓ : Bool) (T : Rect d k) (δ : ℝ) : Prop :=
  ∀ b : I, size (part P i (!(sign b 1))*T*Sprig.read Q R ℓ b) ≤ rate ℓ (sign b 0)*δ

theorem basic (P : Fin l → Obs d) (x : Fin l) (i : J)
    (V : I → I → Bool) (v : Test V i) (p : Signal (P x) i Q R ℓ T δ) :
    (∑ a, ∑ b, if V a b then 0 else entry s P (.inl x) a T (Sprig.read Q R ℓ b)) ≤ (225000*δ)^2 := by
  have f (b : I) : (∑ a, if V a b then 0 else entry s P (.inl x) a T (Sprig.read Q R ℓ b)) ≤
      (rate ℓ (sign b 0)*δ)^2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (rectHSNorm_nonneg _ _) (p b) 2)
    rw [Matrix.mul_assoc,part_energy]
    refine sum_le_sum fun a _ => ?_
    cases e : V a b
    · simp only [Bool.false_eq_true,if_false,entry,operator,flipped,Sum.elim_inl,
        v _ _ e,if_true,Matrix.mul_assoc]
      ring_nf; exact le_rfl
    · simp only [if_true]
      split <;> positivity
  rw [sum_comm]
  apply (sum_le_sum (s:=univ) fun b _ => f b).trans
  rw [charge]
  linarith only [sq_nonneg δ]

theorem paired (P W : Obs d) (i j : J) (V : I → I → Bool)
    (e : i ≠ j) (v : Test V i) (p : Signal P i Q R ℓ T δ)
    (w : size (comm P W i j T)^2 ≤ (240000*δ)^2) :
    (∑ a, ∑ b, if V a b then 0 else
      blend (part P i (sign a i)) (part W j (sign a j)) T (Sprig.read Q R ℓ b)) ≤ (580000*δ)^2 := by
  let X := comm P W i j T
  have f (b : I) :
      6*(∑ a : I, if V a b then 0 else
       blend (part P i (sign a i)) (part W j (sign a j)) T (Sprig.read Q R ℓ b)) ≤
      30*(rate ℓ (sign b 0)*δ)^2 + 8*size (X * Sprig.read Q R ℓ b)^2 := by
    have h : 32*(rate ℓ (sign b 0)*δ)/32 = rate ℓ (sign b 0)*δ := by ring
    have y := column (P:=P) (T:=T) (ε:=32*(rate ℓ (sign b 0)*δ)) e (Sprig.read Q R ℓ b)
      (fun a => V a b) (fun a a' u t => (v _ _ u).trans (v _ _ t).symm)
      (by
        intro a u
        rw [h,v _ _ u]
        linarith only [pow_le_pow_left₀ (rectHSNorm_nonneg _ _) (p b) 2,sq_nonneg (rate ℓ (sign b 0)*δ)]) W
    rw [h] at y
    exact y
  have z := sum_le_sum (s:=univ) fun b _ => f b
  rw [← Finset.mul_sum,sum_add_distrib,← Finset.mul_sum,charge,← Finset.mul_sum,mass] at z
  change size X^2 ≤ _ at w
  rw [sum_comm]
  linarith only [z,w,sq_nonneg δ]

#print axioms basic
#print axioms paired
end
end MIPStar.Connes.Phase3Small.Bud
