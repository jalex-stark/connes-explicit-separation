module

public import Connes.Sail.Lift

@[expose] public section
/-! Reverse the elementary roots in the unweighted coordinate. The
opposite shear is the inverse transpose of the original one. -/
namespace MIPStar.Connes.Braid

open ConnesCrown ConnesModel ConnesSeven ConnesRel

variable {G H : Type} [Group G] [Group H]

theorem reverse_ck (x y : G) : ck x y = (ck y x)⁻¹ := by
  unfold ck
  group

theorem e_inv {A : Type} [AddCommGroup A] (r : Pair) (f : A →+ A) :
    (E r f)⁻¹ = E r (-f) := AddEquiv.ext fun _ => rfl

theorem dual_root {i j k : Pair} (o : Oriented i j k) :
    ck (subst19 (sigma j))⁻¹ (subst19 (sigma i))⁻¹ = (subst19 (sigma k))⁻¹ := by
  rw [reverse_ck, ← map_inv, ← map_inv, ← map_ck]
  congr 2
  rw [ck_cm, sigma, sigma, e_inv, e_inv, root o]
  apply AddEquiv.ext
  intro x
  cases k <;> simp [sigma,E_apply,row]

/-- Unweighted signed backward rotation, sending b to a. -/
def back : Aut where
  toFun x := (x.2.1, -x.2.2, -x.1)
  invFun x := (-x.2.2, x.1, -x.2.1)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by simp [add_comm]

def root : Aut := (E .r12 (trn 0))⁻¹

theorem back_cube : back ^ 3 = 1 := by
  apply AddEquiv.ext
  intro x
  rw [pow_succ,pow_two]
  simp [back,AutComposition.mul_apply]

theorem back_b : ad back b0 = a0 := by
  rw [ad,mul_inv_eq_iff_eq_mul]
  apply AddEquiv.ext
  intro x
  simp [back,b0,a0,AutComposition.mul_apply,E_apply,row,trn_zero,add_comm]

theorem back_a : ad back a0 = root := by
  rw [ad,mul_inv_eq_iff_eq_mul]
  apply AddEquiv.ext
  intro x
  rw [root,e_inv]
  simp [back,a0,AutComposition.mul_apply,E_apply,row,trn_zero]

theorem fixes_root (e : AddAut Z) : ad (subst19 e) root = root := by
  have h : Commute (subst19 e) (E .r12 (trn 0)) := by
    exact mul_inv_eq_iff_eq_mul.mp (by simpa [ad] using conjugate .r12 e 0)
  exact mul_inv_eq_iff_eq_mul.mpr h.inv_right.eq

theorem moves : ck (ck root b0) (ck a0 root) = root := by
  have h : ck root b0 = E .r32 (trn 0) := by
    rw [reverse_ck,root,b0,e_inv,ck_cm,ConnesModel.root .o312,e_inv]
    apply AddEquiv.ext
    intro x
    simp [E_apply,row,trn_zero]
  have k : ck a0 root = E .r13 (trn 0) := by
    rw [reverse_ck,root,a0,e_inv,ck_cm,ConnesModel.root .o123,e_inv]
    apply AddEquiv.ext
    intro x
    simp [E_apply,row,trn_zero]
  rw [h,k,reverse_ck,ck_cm,ConnesModel.root .o132,trn_comp,zero_add]
  rfl

end MIPStar.Connes.Braid
