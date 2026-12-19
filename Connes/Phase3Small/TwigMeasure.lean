import Connes.Phase3Small.TwigAnti
import Connes.Phase3Small.Tack

namespace MIPStar.Connes.Phase3Small.Twig
open Square Weft Matrix Finset
open Win (sign)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε h : ℝ}

def flip (a : I) : I := ![3,2,1,0] a

theorem flip0 (a : I) : sign (flip a) 0 = !(sign a 0) := by revert a; decide
theorem flip2 (a : I) : sign (flip a) 2 = sign a 2 := by revert a; decide

theorem row_two (P : Obs d) (j : J) :
    (P.row j).val = 1 - (2:ℂ) • part P j true := by
  apply P.ext
  intro i
  change P.eval (fun a => pm (sign a j)) * P.P i = _
  rw [sub_mul,smul_mul_assoc,one_mul,part,Obs.pick,Obs.at_right,Obs.at_right]
  cases sign i j <;> simp [pm,bit,two_smul]

theorem halves (P : Obs d) (j : J) : part P j true + part P j false = 1 := by
  simpa only [Fintype.sum_bool] using part_sum P j

theorem kick {C : U d} {P : Obs d} (a : Anti C (P.row 0) T h) :
    Square.Close (h/2) (part P 0 true*(C.val*T)) (C.val*(part P 0 false*T)) := by
  have m : part P 0 false = 1 - part P 0 true := by
    rw [← halves P 0]; abel
  rw [Anti,row_two,Matrix.sub_mul,Matrix.sub_mul,Matrix.one_mul,Matrix.one_mul,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_sub,Matrix.mul_smul,two_smul,two_smul] at a
  rw [m,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub]
  apply Tilt.halve
  rw [Square.Close] at a ⊢
  apply le_trans _ a
  rw [← size_neg (C.val*T - _ - -_)]
  apply le_of_eq
  congr 1
  abel

/-- On a suppressed branch, apply C then keep only the third sign. -/
def reread (P : Obs d) (C : U d) (a : I) :=
  part P 2 (sign a 2) * (if sign a 0 then (1 : U d) else C).val * part P 0 (sign a 0)

theorem total (P : Obs d) (C : U d) :
    ∑ a, (reread P C a)ᴴ * reread P C a = 1 := by
  let V : Bool → U d := fun b => if b then 1 else C
  let op (v w : Bool) := part P 2 w * (V v).val * part P 0 v
  let f : Bool × Bool → M d := fun t => (op t.1 t.2)ᴴ * op t.1 t.2
  let p := twoBits (by decide : (0:J) ≠ 2)
  change ∑ a, f (p a) = 1
  rw [p.sum_comp, Fintype.sum_prod_type, ← part_sum P 0]
  apply sum_congr rfl
  intro v _
  have step (w : Bool) : f (v,w) = part P 0 v * (V v).valᴴ * part P 2 w * (V v).val * part P 0 v := by
    dsimp only [f,op]
    rw [conjTranspose_mul,conjTranspose_mul,
      (part_proj _ _ _).isSelfAdjoint.isHermitian.eq,
      (part_proj _ _ _).isSelfAdjoint.isHermitian.eq]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ (part P 2 w) (part P 2 w),(part_proj _ _ _).isIdempotentElem.eq]
  simp_rw [step]
  rw [← Finset.sum_mul,← Finset.sum_mul,← Finset.mul_sum, part_sum,Matrix.mul_one,
    Matrix.mul_assoc _ (V v).valᴴ,show (V v).valᴴ * (V v).val = 1 from (V v).property.1,
    Matrix.mul_one,(part_proj _ _ _).isIdempotentElem.eq]

theorem diagonal (Q : Obs d) (b : I) : part Q 2 (sign b 2) * part Q 0 (sign b 0) = Q.P b := by
  apply (Tide.meter Q).ext
  intro i
  change part Q 2 _ * part Q 0 _ * Q.P i = Q.P b * Q.P i
  rw [Matrix.mul_assoc,part,part,Obs.pick,Obs.pick,Q.at_right,Matrix.mul_smul,
    Q.at_right]
  by_cases h : b=i
  · subst i; simp [bit,Q.ok.idem]
  · rw [Q.ok.orth _ _ h]
    by_cases a : sign b 2 = sign i 2
    · have z : sign b 0 ≠ sign i 0 := fun k => h ((twoBits (by decide : (2:J) ≠ 0)).injective
        (Prod.ext a k))
      simp [bit,Ne.symm z]
    · simp [bit,Ne.symm a]

theorem active (P : Obs d) (C : U d) (a : I) (e : sign a 0 = true) :
    reread P C a = P.P a := by
  rw [reread,if_pos e,show (1:U d).val = 1 from rfl,Matrix.mul_one,diagonal]

theorem inactive (P : Obs d) (C : U d) (a : I) (e : sign a 0 = false)
    (p : Anti C (P.row 0) T h) :
    Square.Close (h/2) (reread P C a*T) (P.P (flip a)*(C.val*T)) := by
  have q := (kick p).symm.lproj (part_proj P 2 (sign a 2))
  rw [reread,e,if_neg (by decide), ← diagonal,flip2,flip0,e,Bool.not_false]
  simpa only [Matrix.mul_assoc] using q

#print axioms total
#print axioms inactive
end
end MIPStar.Connes.Phase3Small.Twig
