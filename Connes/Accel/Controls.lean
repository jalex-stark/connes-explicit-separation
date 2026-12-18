module

public import Connes.Weighted.Propagate

@[expose] public section
/-! Isolate precisely the individual endpoint tests needed after a heat
path. The two gap arguments only require the averaged test prices. -/
namespace MIPStar.Connes.Accel

open ThomGame.Analysis Crown ConnesSeven Weighted
variable {d : ℕ} {B : Base d} {X : CMatrix d} {e s : ℝ}

theorem turn_fixed (h : Passed X e (rotation B)) (hx : IsSelfAdjoint X) :
    disp B.r (rotateMap B.r X) ≤ 2*e := by
  have l : act B.r (act B.r⁻¹ X) = X := by
    simpa only [inv_inv] using matrixUnitaryConjugation_inv B.r⁻¹ X
  have m : hsNorm (act (B.r*B.r) X - act B.r⁻¹ X) ≤ 2*e := (h 0).action hx
  rw [disp, rotate_eq, act_scale, map_add, map_add, l, ← act_mul, ← smul_sub,
    show act B.r X + act (B.r*B.r) X + X - (X + act B.r X + act B.r⁻¹ X) =
      act (B.r*B.r) X - act B.r⁻¹ X by abel, hs_scale, abs_of_pos (by norm_num : (0 : ℝ) < 1/3)]
  linarith only [m, hsNorm_nonneg (act (B.r*B.r) X - act B.r⁻¹ X)]

theorem turn_other (h : Passed X e (rotation B)) (hx : IsSelfAdjoint X) (he : e ≤ s)
    (hs : Real.sqrt (cost B.shears X) ≤ s) :
    B.Other (rotateMap B.r X) (9*s) := by
  have p := (Real.sqrt_nonneg _).trans hs
  have m (i : Fin 6) : disp (B.shears i) X ≤ 5*s :=
    (disp_le_sqrt _ _ _ (k:=5) (by norm_num) (by norm_num)).trans
      (mul_le_mul_of_nonneg_left hs (by norm_num))
  have ht : disp B.t X ≤ 5*s := m 0
  have hu : disp B.u X ≤ 5*s := m 3
  have hv : disp B.v X ≤ 5*s := m 4
  have pu : disp (ad B.r B.u) X ≤ 9*s :=
    ((h 1).disp hx).trans (by change disp B.v X + 2*e ≤ _; linarith only [hv,p,he])
  have pv : disp (ad B.r⁻¹ B.v) X ≤ 9*s :=
    ((h 2).disp hx).trans (by change disp B.u X + 2*e ≤ _; linarith only [hu,p,he])
  have a1 : disp B.t X ≤ 9*s := by linarith only [ht,p]
  have a2 : disp B.u X ≤ 9*s := by linarith only [hu,p]
  have a3 : disp B.v X ≤ 9*s := by linarith only [hv,p]
  refine ⟨(turn_fixed h hx).trans (by linarith only [p,he]), disp_rotate _ _ a1 a2 a3,
    disp_rotate _ _ a2 pu ?_, disp_rotate _ _ a3 ?_ pv⟩
  · rw [Base.u, ad_cancel']; exact a1
  · rw [Base.v, ad_cancel]; exact a1

#print axioms turn_other

theorem from_suffix (h : Passed X e (propagation B)) (hx : IsSelfAdjoint X) (i : Fin 5) :
    Compared B (act (suffix B i) X) e := by
  intro j
  apply compare_disp
  rw [← act_mul, ← act_mul]
  exact (h (i,j)).action hx

theorem inverse_small (h : Passed X e (propagation B)) (hx : IsSelfAdjoint X)
    (he : 0 ≤ e) (hs : e ≤ s) (a : B.Small X (20*s)) (i : Fin 9) :
    B.Small (act (B.G i)⁻¹ X) (512*s) := by
  have i0 : Compared B X e := by
    have l : act (1 : UnitaryMatrix d) X = X := by
      change (1 : CMatrix d)*X*star (1 : CMatrix d) = X
      simp
    have m : Compared B (act 1 X) e := from_suffix h hx 0
    rwa [l] at m
  have i1 : Compared B (act B.r⁻¹ X) e := from_suffix h hx 1
  have i2 : Compared B (act B.r X) e := from_suffix h hx 2
  have i3 : Compared B (act B.t⁻¹ (act B.r⁻¹ X)) e := by
    rw [← act_mul]; exact from_suffix h hx 3
  have i4 : Compared B (act B.t⁻¹ (act B.r X)) e := by
    rw [← act_mul]; exact from_suffix h hx 4
  fin_cases i
  · exact (a.inside 0).mono (by linarith only [he,hs])
  · exact (a.inside 1).mono (by linarith only [he,hs])
  · exact (a.inside 2).mono (by linarith only [he,hs])
  · exact (a.inside 3).mono (by linarith only [he,hs])
  · exact (a.inside 4).mono (by linarith only [he,hs])
  · exact (i0.rotate a he).mono (by linarith only [he,hs])
  · exact (i0.shear a).mono (by linarith only [he,hs])
  · change B.Small (act (ad B.r B.t)⁻¹ X) _
    rw [ad, mul_inv_rev, inv_inv, mul_inv_rev, act_mul, act_mul]
    exact (i3.back (i1.shear (i0.rotate a he)) he).mono (by linarith only [he,hs])
  · change B.Small (act (ad B.r⁻¹ B.t)⁻¹ X) _
    rw [ad, mul_inv_rev, inv_inv, mul_inv_rev, inv_inv, act_mul, act_mul]
    exact (i4.rotate (i2.shear (i0.back a he)) he).mono (by linarith only [he,hs])

#print axioms inverse_small
end MIPStar.Connes.Accel
