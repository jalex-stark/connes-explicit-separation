import Connes.Phase3Obstruction.LedgerInvoice
import Connes.Phase3Gap.PointRaw

/-! Preserve the prices used specifically in the three shear terms,
and distinguish the bases that are fixed across the three sheets
from the one base that changes sheet. -/
namespace MIPStar.Connes.Phase3Gap.Pilot
open AltPort Crown Weighted ConnesSeven FiveSharp Accel Square Crest Point
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 32768
variable {d k : ℕ} {Z : Rect d k} {B : Base d} {D : CMatrix d}
    {η ε s x y : ℝ}

structure Swing (B : Base d) (R : ℕ → U d → U d → Prop) : Prop where
  cycle : R 6 (B.r^3) 1
  tp : R 1400 (ck B.t B.p) 1
  up : R 1400 (ck B.u B.p) 1
  qp : R 2500 (ck B.q B.p) B.u

theorem shear (f : Swing B (fun i => WeightedNear D ((i:ℝ)*s)))
    (r : disp B.r D ≤ s) (t : disp B.t D ≤ s) :
    Phase3Obstruction.Ledger.Shear B D s := by
  have p := (disp_pos _ _).trans r
  have u : disp B.u D ≤ 3*s := (ad_disp _ _ _).trans (by linarith only [r,t])
  have v : disp B.v D ≤ 3*s := (ad_disp _ _ _).trans (by rw [disp_inv]; linarith only [r,t])
  have m : disp B.p D ≤ 8*s := (disp_ck _ _ _).trans (by linarith only [t,u])
  have z : disp B.q D ≤ 12*s := (disp_ck _ _ _).trans (by linarith only [u,v])
  have j := disp_one D
  refine ⟨r,t,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · simpa only [Nat.cast_ofNat] using f.cycle
  · exact (disp_pow B.r 3 D).trans (by push_cast; linarith only [r,p])
  · linarith only [j,p]
  · simpa only [Nat.cast_ofNat] using f.tp
  · exact (disp_ck _ _ _).trans (by linarith only [t,m,p])
  · linarith only [j,p]
  · simpa only [Nat.cast_ofNat] using f.up
  · exact (disp_ck _ _ _).trans (by linarith only [u,m,p])
  · linarith only [j,p]
  · simpa only [Nat.cast_ofNat] using f.qp
  · exact (disp_ck _ _ _).trans (by linarith only [z,m,p])
  · linarith only [u,p]

theorem shift [NeZero d] {a : U d} {b : U k} {i : ℕ} {t : ℂ}
    (m : Moves Z η i a b) (w : 2*(71/100*(‖t‖ *((i:ℝ)*η))) ≤ x) :
    disp a (weight (t • Z)) ≤ x :=
  (Point.control ((show Step ((i:ℝ)*η) Z Z a b from m).scale t)).trans w

#print axioms shear
#print axioms shift
end
end MIPStar.Connes.Phase3Gap.Pilot
