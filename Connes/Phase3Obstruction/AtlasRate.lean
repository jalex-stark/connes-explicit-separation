import Connes.Phase3Obstruction.AtlasFlatBill

/-! Sum the fees for the ten pairs and the eight elementary tests,
as in FareRate. Here the transfer of the flat commutator around
the three-cycle also keeps its own cost. -/
namespace MIPStar.Connes.Phase3Obstruction.Atlas
open Central (axisTest centerTest axes corners)
open Positive (lampCost lampCostEq evalLamp)
open AltPort Crown Weighted Hinge Accel FiveSharp Finset ConnesSeven
set_option maxHeartbeats 1900000
set_option maxRecDepth 12000
noncomputable section
variable {d : ℕ} {X D : CMatrix d} {B : Base d} {L s x y : ℝ} {p : Prices}

theorem flats (v : Ledger.Shear B D s) (w : Ledger.Motion B D x y) (f : Fine B D p) :
    WeightedNear D p.cd (ck B.c B.d1) 1 ∧
    WeightedNear D (p.cd+2*x) (ck B.c B.e) 1 ∧
    WeightedNear D (p.cd+72*s+54*x+64*y) (ck B.d1 B.e) 1 := by
  have t := ad_move f.cd B.r
  have u := ad_move f.cd B.r⁻¹
  rw [ad_ck] at t
  rw [ad_ck,Base.d1,ad_cancel',disp_inv] at u
  refine ⟨f.cd,?_,?_⟩
  · have h := u.symm.left (ck (ad B.r⁻¹ B.c) B.c)⁻¹
    rw [mul_one,inv_mul_cancel,show (ck (ad B.r⁻¹ B.c) B.c)⁻¹ = ck B.c B.e by
      unfold Base.e ck; group] at h
    exact h.mono (by linarith only [w.r])
  · have d1 : disp B.d1 D ≤ 3*x+4*y := letters w 3
    have c : WeightedNear D (6*(6*s)+3*(x+4*y)+2*disp B.r D) (ad B.r B.d1) B.e :=
      (cycle_fwd v.cycle (dc w)).near
    have m := comm_pair (WeightedNear.refl D B.d1) c
    exact (m.symm.trans t).mono (by linarith only [w.r,d1,ad_disp B.r B.d1 D,xx w,yy w])

def pairRate (p : Prices) (x y α β δ L : ℝ) :=
  11/5 * charge (commute x y α) (commute x y β) (arm x y) (link x y)
    (order p x y) (span x y) δ + 176*L

def plainRate (p : Prices) (x y e L : ℝ) := 11/5*flatMean e (span x y) (order p x y)+176*L

end
end MIPStar.Connes.Phase3Obstruction.Atlas
