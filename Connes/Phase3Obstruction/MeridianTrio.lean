import Connes.Phase3Obstruction.MeridianPair

/-! Sum over the three orientations. The correction has a favorable
sign and the three differences of mixed products cancel. -/
namespace MIPStar.Connes.Phase3Obstruction.Meridian
open Crown AltPort ConnesSeven Weighted Hinge Heat Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000
variable {d n : ℕ} {q : ℝ} {r s t : UnitaryMatrix d} {X : CMatrix d} {B : Base d}

theorem central (h : triple s t X q) :
    1000*disp (ck s t) X^2 + 180*correction (metric d) (offset s⁻¹ X) (offset t⁻¹ X)
      (offset s X) (offset t X) ≤
      3670*disp s X^2+2790*disp t X^2+360*((metric d).dot (offset s⁻¹ X) (offset s X)-
        (metric d).dot (offset t⁻¹ X) (offset t X))+27000000000*q^2 := by
  have a := triangleCell h.1 h.2.1 (by rw [inv_inv];exact h.2.2) (by unfold ck;group)
  rwa [disp_inv,disp_inv,disp_inv,inv_inv,inv_inv] at a

theorem shears [NeZero d] (hp : 0 ≤ X) (hu : X ≤ 1) (h : Solar.Paid.first B n X ≤ q^2) :
    24*cost B.shears X ≤ 746/100*(disp B.t X ^ 2 + disp B.u X ^ 2 + disp B.v X ^ 2) +
      81000000*q^2 := by
  have l := cost_sum B.shears X
  simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero,Nat.cast_ofNat] at l
  change disp B.t X ^ 2 + (disp (ck B.t B.u) X ^ 2 + (disp (ck B.u B.v) X ^ 2 +
    (disp B.u X ^ 2 + (disp B.v X ^ 2 + disp (ck B.v B.t) X ^ 2)))) =
      4 * 6 * cost B.shears X at l
  obtain ⟨a,b,c⟩ := sites hp hu h
  have t := cycle (metric d) (offset B.t⁻¹ X) (offset B.u⁻¹ X) (offset B.v⁻¹ X)
      (offset B.t X) (offset B.u X) (offset B.v X)
  linarith only [l,central a,central b,central c,t]

#print axioms shears
end MIPStar.Connes.Phase3Obstruction.Meridian
