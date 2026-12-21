import Connes.Phase3Obstruction.LedgerSigns
import Connes.Phase3Obstruction.LedgerMotion

/-! Apply FareInvoice with independent motion and shear scales.
The nonflat, flat and tip estimates retain the original hypothesis. -/
namespace MIPStar.Connes.Phase3Obstruction.Ledger
open AltPort Crown Weighted Hinge Accel FiveSharp Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Brisk (baseCost rateTip boundTip)
open Fare (Tuned tuned)
open Model (pathPos potTrack potBlocks probeBudget)
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
noncomputable section
variable {d n k i : ℕ} [NeZero d] {X D : CMatrix d} {B : Base d} {ε L s x y : ℝ}

open RootSOS RootSOS.Witness in
omit [NeZero d] in
theorem shearBound (u : Shear B D ε) (h : Tuned D X L) : shearPrice B X ≤ Fare.shearRate ε L := by
  change 1/2*toll B.shears X ≤ _
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/2)
  rw [toll_eq]
  have m (p : Site) :
      coef p * probe (endpoints B.shears p) X ≤
        (5*ε^2) * (coef p * Fare.site p ^ 2) + coef p * (5*L) := by
    apply (mul_le_mul_of_nonneg_left (h.middle (endpointsTight u p)) (coef_pos p)).trans_eq
    change coef p * (5*(Fare.site p*ε)^2+5*L) = _
    ring
  apply (sum_le_sum (s:=univ) fun p _ => m p).trans
  rw [sum_add_distrib,←mul_sum,←sum_mul,coef_sum]
  linarith only [mul_le_mul_of_nonneg_left Fare.mean (sq_nonneg ε)]

def load (n k : ℕ) (ε x y : ℝ) := (101/100*k+1:ℝ) * path n x y + 202*(7*ε)^2

end
end MIPStar.Connes.Phase3Obstruction.Ledger
