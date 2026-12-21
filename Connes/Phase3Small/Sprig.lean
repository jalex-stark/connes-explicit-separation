import Connes.Phase3Small.TackCost

/-! Complete a ternary old column as a POVM. Read the control first,
then either use that column's observed sign or read another column.
The loss for control-only comparisons is unchanged. -/
namespace MIPStar.Connes.Phase3Small.Sprig
open Square Matrix AltPort Weft Phase3Weft
open Win (sign)
open Finset
open Mux (Meter)
noncomputable section
variable {d k n m l t : ℕ} (Q R : Obs k) (ℓ : Bool)

def choose (Q R : Obs k) (ℓ v : Bool) := if v=ℓ then Q else R

def read (b : I) := part Q 0 (sign b 0) * part (choose Q R ℓ (sign b 0)) 1 (sign b 1)

theorem full : ∑ b, (read Q R ℓ b)ᵀᴴ * (read Q R ℓ b)ᵀ = 1 := by
  have e : ∑ b, read Q R ℓ b * (read Q R ℓ b)ᴴ = 1 := by
    let f : Bool × Bool → M k := fun s =>
      let V := part Q 0 s.1 * part (choose Q R ℓ s.1) 1 s.2
      V * Vᴴ
    change ∑ b, f (twoBits (by decide : (0:J) ≠ 1) b) = 1
    rw [(twoBits _).sum_comp f,Fintype.sum_prod_type,← part_sum Q 0]
    refine Finset.sum_congr rfl fun v _ => ?_
    let P := choose Q R ℓ v
    have h (w : Bool) : f (v,w) = part Q 0 v * part P 1 w * part Q 0 v := by
      simp only [f,P,conjTranspose_mul,(part_proj _ _ _).isSelfAdjoint.isHermitian.eq]
      rw [← Matrix.mul_assoc,Matrix.mul_assoc (part Q 0 v),
        (part_proj _ _ _).isIdempotentElem.eq]
    simp_rw [h]
    rw [← Finset.sum_mul,← Finset.mul_sum,part_sum,Matrix.mul_one,
      (part_proj _ _ _).isIdempotentElem.eq]
  have t (b : I) : (read Q R ℓ b)ᵀᴴ = (read Q R ℓ b)ᴴᵀ := by rfl
  simp_rw [t,← Matrix.transpose_mul]
  rw [← Matrix.transpose_sum,e,transpose_one]

theorem local_read (b : I) (e : sign b 0 = ℓ) : read Q R ℓ b = Q.P b := by
  rw [read,e,choose,if_pos rfl,← e]
  exact Tack.diagonal Q b

theorem control (X : Rect d k) (f : Bits)
    (e : ∀ b b', sign b 0 = sign b' 0 → f b = f b') :
    (∑ b, if f b then 0 else size (X*read Q R ℓ b)^2) =
    (∑ b, if f b then 0 else size (X*Q.P b)^2) := by
  let p := twoBits (by decide : (0:J) ≠ 1)
  have z (b : I) : read Q Q ℓ b = Q.P b := by
    have i (x : Bool) : choose Q Q ℓ x = Q := by simp [choose]
    rw [read,i]
    exact Tack.diagonal Q b
  let g (i : Bool) := f (p.symm (i,true))
  have l (b : I) : f b = g (sign b 0) := by
    exact e _ _ (congrArg Prod.fst (p.apply_symm_apply (sign b 0,true))).symm
  let r (A : Obs k) (s : Bool × Bool) :=
    if g s.1 then 0 else size (X*(part Q 0 s.1 * part (choose Q A ℓ s.1) 1 s.2))^2
  simp_rw [l,← z]
  change (∑ b, r R (p b)) = ∑ b, r Q (p b)
  rw [p.sum_comp,p.sum_comp,Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : g i
  · simp only [r,h,Bool.false_eq_true,if_false,← Matrix.mul_assoc,Tack.split]
  · simp [r,h]

variable {s : Layout n l t} {T : Rect d k}

theorem double (X Y : Rect d k) (Q R : Obs k) (f : Bits)
    (e : ∀ b b', sign b 0 = sign b' 0 → f b = f b') :
    (∑ b, if f b then 0 else (size (X*read Q R ℓ b)^2 + size (Y*read Q R ℓ b)^2)/2) =
    (∑ b, if f b then 0 else (size (X*Q.P b)^2 + size (Y*Q.P b)^2)/2) := by
  have y (f : Bool) (a b : ℝ) :
      (if f then 0 else (a+b)/2) = ((if f then 0 else a)+(if f then 0 else b))/2 := by
    cases f <;> simp
  simp_rw [y,← Finset.sum_div,Finset.sum_add_distrib,control Q R ℓ X f e,control Q R ℓ Y f e]

theorem unchanged (V : I → I → Bool)
    (z : (∀ a b, sign b 0 ≠ ℓ → V a b = true) ∨
      (∀ a b v, sign b 0 = sign v 0 → V a b = V a v))
    (P : Fin l → Obs d) (x : Fin l ⊕ Fin t) (Q R : Obs k) :
    (∑ a, ∑ b, if V a b then 0 else entry s P x a T (read Q R ℓ b)) =
    (∑ a, ∑ b, if V a b then 0 else entry s P x a T (Q.P b)) := by
  refine sum_congr rfl fun a _ => ?_
  rcases z with h|h
  · refine sum_congr rfl fun b _ => ?_
    by_cases e : sign b 0 = ℓ
    · rw [local_read _ _ _ b e]
    · simp only [h _ _ e,if_true]
  · exact double _ _ _ _ _ _ (h a)

#print axioms unchanged
#print axioms full
#print axioms control
end
end MIPStar.Connes.Phase3Small.Sprig
