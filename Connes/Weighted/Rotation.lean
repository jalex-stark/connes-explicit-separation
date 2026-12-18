module

public import Connes.Weighted.Local

@[expose] public section
/-! Averaging at a single tested matrix. Compare CrownTwirlBound. -/
namespace MIPStar.Connes.Weighted

open ThomGame.Analysis Crown ConnesSeven
variable {d : ℕ} {B : Base d} {X : CMatrix d} {e s : ℝ}

theorem compare_disp {x y : UnitaryMatrix d}
    (h : hsNorm (act x X - act y X) ≤ 2*e) :
    disp x X ≤ disp y X + 2*e :=
  (triangle _ (act y X) _).trans ((add_le_add_left h _).trans_eq (add_comm _ _))

theorem Pass.disp {p : Test d} (h : Pass X e p) (hx : IsSelfAdjoint X) :
    Crown.disp p.1 X ≤ Crown.disp p.2 X + 2*e :=
  compare_disp (h.action hx)

theorem Tested.fixed (h : Tested B X e) (hx : IsSelfAdjoint X) :
    disp B.r (rotateMap B.r X) ≤ 2*e := by
  have l : act B.r (act B.r⁻¹ X) = X := by
    simpa only [inv_inv] using matrixUnitaryConjugation_inv B.r⁻¹ X
  have m : hsNorm (act (B.r*B.r) X - act B.r⁻¹ X) ≤ 2*e := (h.turn 0).action hx
  rw [disp, rotate_eq, act_scale, map_add, map_add, l, ← act_mul, ← smul_sub,
    show act B.r X + act (B.r*B.r) X + X - (X + act B.r X + act B.r⁻¹ X) =
      act (B.r*B.r) X - act B.r⁻¹ X by abel, hs_scale, abs_of_pos (by norm_num : (0 : ℝ) < 1/3)]
  linarith only [m, hsNorm_nonneg (act (B.r*B.r) X - act B.r⁻¹ X)]

theorem Tested.other (h : Tested B X e) (hx : IsSelfAdjoint X) (he : e ≤ s)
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
    ((h.turn 1).disp hx).trans (by change disp B.v X + 2*e ≤ _; linarith only [hv,p,he])
  have pv : disp (ad B.r⁻¹ B.v) X ≤ 9*s :=
    ((h.turn 2).disp hx).trans (by change disp B.u X + 2*e ≤ _; linarith only [hu,p,he])
  have a1 : disp B.t X ≤ 9*s := by linarith only [ht,p]
  have a2 : disp B.u X ≤ 9*s := by linarith only [hu,p]
  have a3 : disp B.v X ≤ 9*s := by linarith only [hv,p]
  refine ⟨(h.fixed hx).trans (by linarith only [p,he]), disp_rotate _ _ a1 a2 a3,
    disp_rotate _ _ a2 pu ?_, disp_rotate _ _ a3 ?_ pv⟩
  · rw [Base.u, ad_cancel']; exact a1
  · rw [Base.v, ad_cancel]; exact a1

#print axioms Tested.other
end MIPStar.Connes.Weighted
