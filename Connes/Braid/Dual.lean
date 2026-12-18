module

public import Connes.Braid.Twist

@[expose] public section
/-! The unsigned relators on the opposite shear coordinate. -/
namespace MIPStar.Connes.Braid

open ConnesCrown ConnesModel ConnesSeven ConnesRel

/-- Inverse transpose of the forward shear. -/
def dual : Aut := (subst19 (sigma .r21))⁻¹

theorem dual_u : ad r0 dual = (subst19 (sigma .r32))⁻¹ := by
  rw [dual,r0,← map_inv,← map_ad,← map_inv,ad]
  apply congrArg subst19
  rw [← inv_inj,inv_inv, mul_inv_rev,mul_inv_rev,inv_inv,inv_inv]
  rfl

theorem dual_v : ad r0⁻¹ dual = (subst19 (sigma .r13))⁻¹ := by
  rw [dual,r0,← map_inv,← map_inv,← map_ad,← map_inv,ad]
  apply congrArg subst19
  rw [← inv_inj,inv_inv,mul_inv_rev,mul_inv_rev,inv_inv,inv_inv]
  rfl

theorem dual_p : ck dual (ad r0 dual) = (subst19 (sigma .r31))⁻¹ := by
  rw [dual_u]
  exact dual_root .o321

theorem dual_q :
    ck (ad r0 dual) (ad r0⁻¹ dual) = (subst19 (sigma .r12))⁻¹ := by
  rw [dual_u,dual_v]
  exact dual_root .o132

private theorem dual_fixes (e : AddAut Z) (i : Pair) :
    (subst19 e)⁻¹ * E i (trn 0) = E i (trn 0) * (subst19 e)⁻¹ := by
  rw [← map_inv]
  apply mul_inv_eq_iff_eq_mul.mp
  simpa [ad] using conjugate i e⁻¹ 0

theorem geometry : Geometry b0 a0 root r0 dual := by
  have f : ad r0 root = root := fixes_root _
  have g : ad r0⁻¹ root = root := by rw [r0,← map_inv]; exact fixes_root _
  have h : ad dual root = root := by rw [dual,← map_inv]; exact fixes_root _
  refine ⟨?_,?_,r_order, ConnesCrown.geometry.rb⟩
  · constructor
    · exact ConnesCrown.geometry.ra
    · rw [f]
    · rw [reverse_ck]
      exact (show Commute _ _ from ConnesCrown.geometry.ab_b).inv_left.eq
    · rw [reverse_ck]
      exact (show Commute _ _ from ConnesCrown.geometry.ab_a).inv_left.eq
    · rw [dual_p]
      have e : Commute (subst19 (sigma .r21)) (subst19 (sigma .r31)) := by
        rw [Commute,SemiconjBy,← map_mul,← map_mul]
        exact congrArg subst19 ((comm_iff _ _).mp (col_comm .o321 _ _))
      exact e.inv_left.inv_right.eq
    · rw [dual_p,dual_u]
      have e : Commute (subst19 (sigma .r32)) (subst19 (sigma .r31)) := by
        rw [Commute,SemiconjBy,← map_mul,← map_mul]
        exact congrArg subst19 ((comm_iff _ _).mp (row_comm .o321 _ _))
      exact e.inv_left.inv_right.eq
    · rw [dual_q,dual_p,dual_u]
      exact dual_root .o312
    · exact dual_fixes _ _
    · exact dual_fixes _ _
    · exact mul_inv_eq_iff_eq_mul.mp h
    · rw [g]
      exact mul_inv_eq_iff_eq_mul.mp h
    · rw [f,h,moves]
  · apply (MulAut.conj back).injective
    rw [map_pow,map_one,← ad_eq,back_b,a_order]

theorem dual_four : Four b0 r0 dual back := by
  rw [Four,back_b,back_a,back_cube]
  exact ⟨geometry,Commute.one_left _⟩

end MIPStar.Connes.Braid
