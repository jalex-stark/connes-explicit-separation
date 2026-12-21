import Connes.Phase3Small.DockDelivery

/-! Complete a ternary old column as a POVM. Read the control first,
then either use that column's observed sign or read another column.
The loss for control-only comparisons is unchanged. -/
namespace MIPStar.Connes.Phase3Small.Tack
open Square Matrix AltPort Weft Phase3Weft
open Win (sign)
open Mux (Meter)
noncomputable section
variable {d k n m l t : ℕ} (Q R : Obs k)

def choose (Q R : Obs k) (v : Bool) := if v then R else Q

def read (b : I) := part Q 0 (sign b 0) * part (choose Q R (sign b 0)) 1 (sign b 1)

theorem full : ∑ b, (read Q R b)ᵀᴴ * (read Q R b)ᵀ = 1 := by
  have e : ∑ b, read Q R b * (read Q R b)ᴴ = 1 := by
    let f : Bool × Bool → M k := fun s =>
      let V := part Q 0 s.1 * part (choose Q R s.1) 1 s.2
      V * Vᴴ
    change ∑ b, f (twoBits (by decide : (0:J) ≠ 1) b) = 1
    rw [(twoBits _).sum_comp f,Fintype.sum_prod_type,← part_sum Q 0]
    refine Finset.sum_congr rfl fun v _ => ?_
    let P := choose Q R v
    have h (w : Bool) : f (v,w) = part Q 0 v * part P 1 w * part Q 0 v := by
      simp only [f,P,conjTranspose_mul,(part_proj _ _ _).isSelfAdjoint.isHermitian.eq]
      rw [← Matrix.mul_assoc,Matrix.mul_assoc (part Q 0 v),
        (part_proj _ _ _).isIdempotentElem.eq]
    simp_rw [h]
    rw [← Finset.sum_mul,← Finset.mul_sum,part_sum,Matrix.mul_one,
      (part_proj _ _ _).isIdempotentElem.eq]
  have t (b : I) : (read Q R b)ᵀᴴ = (read Q R b)ᴴᵀ := by rfl
  simp_rw [t,← Matrix.transpose_mul]
  rw [← Matrix.transpose_sum,e,transpose_one]

theorem diagonal (b : I) : part Q 0 (sign b 0) * part Q 1 (sign b 1) = Q.P b := by
  apply (Tide.meter Q).ext
  intro i
  change part Q 0 _ * part Q 1 _ * Q.P i = Q.P b * Q.P i
  rw [Matrix.mul_assoc,part,part,Obs.pick,Obs.pick,Q.at_right,Matrix.mul_smul,
    Q.at_right]
  by_cases h : b=i
  · subst i; simp [bit,Q.ok.idem]
  · rw [Q.ok.orth _ _ h]
    by_cases a : sign b 0 = sign i 0
    · have z : sign b 1 ≠ sign i 1 := fun k => h ((twoBits (by decide : (0:J) ≠ 1)).injective
        (Prod.ext a k))
      simp [bit,Ne.symm z]
    · simp [bit,Ne.symm a]

theorem local_read (b : I) (e : sign b 0 = false) : read Q R b = Q.P b := by
  rw [read,e,choose,if_neg (by decide),← e]
  exact diagonal Q b

theorem split (X : Rect d k) (i : J) :
    ∑ b, size (X*part Q i b)^2 = size X^2 := by
  have h := Mux.mass (Ivy.single d) (Tide.slim Q i) X
  simpa only [Fintype.sum_unique,Ivy.single,Matrix.one_mul,Tide.slim_proj] using h

theorem control (X : Rect d k) (f : Bits)
    (e : ∀ b b', sign b 0 = sign b' 0 → f b = f b') :
    (∑ b, if f b then 0 else size (X*read Q R b)^2) =
    (∑ b, if f b then 0 else size (X*Q.P b)^2) := by
  let p := twoBits (by decide : (0:J) ≠ 1)
  have z (b : I) : read Q Q b = Q.P b := by
    have i (x : Bool) : choose Q Q x = Q := by cases x <;> rfl
    rw [read,i]
    exact diagonal Q b
  let g (i : Bool) := f (p.symm (i,true))
  have l (b : I) : f b = g (sign b 0) := by
    exact e _ _ (congrArg Prod.fst (p.apply_symm_apply (sign b 0,true))).symm
  let r (A : Obs k) (s : Bool × Bool) :=
    if g s.1 then 0 else size (X*(part Q 0 s.1 * part (choose Q A s.1) 1 s.2))^2
  simp_rw [l,← z]
  change (∑ b, r R (p b)) = ∑ b, r Q (p b)
  rw [p.sum_comp,p.sum_comp,Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : g i
  · simp only [r,h,Bool.false_eq_true,if_false,← Matrix.mul_assoc,split]
  · simp [r,h]

#print axioms full
#print axioms control
end
end MIPStar.Connes.Phase3Small.Tack
