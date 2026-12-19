import Connes.Phase3Small.CrewCorner
import Connes.Phase3Small.Tack

namespace MIPStar.Connes.Phase3Small.Crew
open Square Weft Matrix Finset
open Win (sign)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε h : ℝ}

def turn (c : J) (a : I) : I :=
  ![![1,0,3,2],![2,3,0,1],![3,2,1,0]] c a

theorem same (c : J) (a : I) : sign (turn c a) c = sign a c := by revert c a; decide
theorem opposite {g c : J} (f : g ≠ c) (a : I) :
    sign (turn c a) g = !(sign a g) := by revert g c a; decide

theorem part_two (P : Obs d) (j : J) (a : I) :
    part P j (sign a j) = P.P a + P.P (turn j a) := by
  have q : ∀ a j b, sign b j = sign a j → b = a ∨ b = turn j a := by decide
  have n : a ≠ turn j a := (show ∀ a j, a ≠ turn j a by decide) a j
  apply P.ext
  intro b
  rw [part,Obs.pick,P.at_right,add_mul]
  by_cases h : sign b j = sign a j
  · rcases q a j b h with rfl|rfl
    · simp [bit,P.ok.idem,P.ok.orth _ _ n.symm]
    · simp [bit,same,P.ok.idem,P.ok.orth _ _ n]
  · have u : a ≠ b := fun z => h (by rw [z])
    have v : turn j a ≠ b := fun z => h (by rw [← z,same])
    simp [bit,h,P.ok.orth _ _ u,P.ok.orth _ _ v]

theorem row_two (P : Obs d) (j : J) :
    (P.row j).val = 1 - (2:ℂ) • part P j true := by
  apply P.ext
  intro i
  change P.eval (fun a => pm (sign a j)) * P.P i = _
  rw [sub_mul,smul_mul_assoc,one_mul,part,Obs.pick,Obs.at_right,Obs.at_right]
  cases sign i j <;> simp [pm,bit,two_smul]

theorem halves (P : Obs d) (j : J) : part P j true + part P j false = 1 := by
  simpa only [Fintype.sum_bool] using part_sum P j

theorem kick {g : J} {C : U d} {P : Obs d} (a : Anti C (P.row g) T h) :
    Square.Close (h/2) (part P g true*(C.val*T)) (C.val*(part P g false*T)) := by
  have m : part P g false = 1 - part P g true := by
    rw [← halves P g]; abel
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

/-- On a suppressed branch, apply C then keep only the other sign. -/
def reread (g c : J) (P : Obs d) (C : U d) (a : I) :=
  part P c (sign a c) * (if sign a g then (1 : U d) else C).val * part P g (sign a g)

theorem total {g c : J} (f : g ≠ c) (P : Obs d) (C : U d) :
    ∑ a, (reread g c P C a)ᴴ * reread g c P C a = 1 := by
  let V : Bool → U d := fun b => if b then 1 else C
  let op (v w : Bool) := part P c w * (V v).val * part P g v
  let D : Bool × Bool → M d := fun t => (op t.1 t.2)ᴴ * op t.1 t.2
  let p := twoBits f
  change ∑ a, D (p a) = 1
  rw [p.sum_comp, Fintype.sum_prod_type, ← part_sum P g]
  apply sum_congr rfl
  intro v _
  have step (w : Bool) : D (v,w) = part P g v * (V v).valᴴ * part P c w * (V v).val * part P g v := by
    dsimp only [D,op]
    rw [conjTranspose_mul,conjTranspose_mul,
      (part_proj _ _ _).isSelfAdjoint.isHermitian.eq,
      (part_proj _ _ _).isSelfAdjoint.isHermitian.eq]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ (part P c w) (part P c w),(part_proj _ _ _).isIdempotentElem.eq]
  simp_rw [step]
  rw [← Finset.sum_mul,← Finset.sum_mul,← Finset.mul_sum, part_sum,Matrix.mul_one,
    Matrix.mul_assoc _ (V v).valᴴ,show (V v).valᴴ * (V v).val = 1 from (V v).property.1,
    Matrix.mul_one,(part_proj _ _ _).isIdempotentElem.eq]

theorem diagonal {g c : J} (f : g ≠ c) (Q : Obs d) (b : I) : part Q c (sign b c) * part Q g (sign b g) = Q.P b := by
  apply (Tide.meter Q).ext
  intro i
  change part Q c _ * part Q g _ * Q.P i = Q.P b * Q.P i
  rw [Matrix.mul_assoc,part,part,Obs.pick,Obs.pick,Q.at_right,Matrix.mul_smul,
    Q.at_right]
  by_cases h : b=i
  · subst i; simp [bit,Q.ok.idem]
  · rw [Q.ok.orth _ _ h]
    by_cases a : sign b c = sign i c
    · have z : sign b g ≠ sign i g := fun k => h ((twoBits f.symm).injective
        (Prod.ext a k))
      simp [bit,Ne.symm z]
    · simp [bit,Ne.symm a]

theorem active {g c : J} (f : g ≠ c) (P : Obs d) (C : U d) (a : I) (e : sign a g = true) :
    reread g c P C a = P.P a := by
  rw [reread,if_pos e,show (1:U d).val = 1 from rfl,Matrix.mul_one,diagonal f]

theorem inactive {g c : J} (f : g ≠ c) (P : Obs d) (C : U d) (a : I) (e : sign a g = false)
    (p : Anti C (P.row g) T h) :
    Square.Close (h/2) (reread g c P C a*T) (P.P (turn c a)*(C.val*T)) := by
  have q := (kick p).symm.lproj (part_proj P c (sign a c))
  rw [reread,e,if_neg (by decide), ← diagonal f,same,opposite f,e,Bool.not_false]
  simpa only [Matrix.mul_assoc] using q

#print axioms part_two
#print axioms total
#print axioms inactive
end
end MIPStar.Connes.Phase3Small.Crew
