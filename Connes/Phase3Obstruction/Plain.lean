import Connes.Phase3Obstruction.Flat

/-! Six of the off-diagonal pairs involve exactly one of the two
fixed lamps. The remaining three pairs of moving lamps, and all five
diagonals, satisfy the ordinary product estimate. -/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Crown.Grid Weighted FiveSharp ConnesSeven Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 650000
set_option maxRecDepth 12000
noncomputable section
variable {d : ℕ} {B : Base d} {D X : CMatrix d} {ε L : ℝ}

theorem flatPairs (u : Raw B D ε) :
    WeightedNear D (340*ε) (ck B.c B.d1) 1 ∧
    WeightedNear D (340*ε) (ck B.c B.e) 1 ∧
    WeightedNear D (340*ε) (ck B.d1 B.e) 1 := by
  have p := u.pos
  have t := ad_move u.cd.near B.r
  have s := ad_move u.cd.near B.r⁻¹
  rw [ad_ck] at t
  rw [ad_ck,Base.d1,ad_cancel',disp_inv] at s
  refine ⟨u.cd.near.mono (by linarith),?_,?_⟩
  · have v := s.symm.left (ck (ad B.r⁻¹ B.c) B.c)⁻¹
    rw [mul_one,inv_mul_cancel,show (ck (ad B.r⁻¹ B.c) B.c)⁻¹ = ck B.c B.e by
      unfold Base.e ck; group] at v
    exact v.mono (by linarith only [u.r,p])
  · have m := comm_pair (WeightedNear.refl D B.d1) u.turn_d.near
    exact (m.symm.trans t).mono (by
      linarith only [u.r,u.d1,ad_disp B.r B.d1 D,p])

theorem flatPanel (u : Raw B D ε) (r : Rate D X L) (a b : Fin 5)
    (c : WeightedNear D (340*ε) (ck (B.H a) (B.H b)) 1) :
    panel B a b X ≤ 8*ε^2*140000^2 + 32*L := by
  rw [eval_panel]
  apply avg_le
  intro i
  apply avg_le
  intro j
  apply avg_le
  intro k
  apply avg_le
  intro n
  obtain ⟨p,q,s,t⟩ := flatBounds (u.section_data a b) c n i j k
  have v : lane B a b i j k n X ≤ 2*(140000*ε)^2+8*L +
      (2*(140000*ε)^2+8*L + (2*(140000*ε)^2+8*L + (2*(140000*ε)^2+8*L))) := by
    rw [lane,LinearMap.sum_apply]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty,sum_empty,add_zero]
    exact add_le_add (r p) (add_le_add (r q) (add_le_add (r s) (r t)))
  exact v.trans_eq (by ring)

end
end MIPStar.Connes.Phase3Obstruction
