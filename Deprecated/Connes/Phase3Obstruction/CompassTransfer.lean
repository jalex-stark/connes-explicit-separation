import Connes.Phase3Obstruction.CompassTransfer
import Deprecated.Connes.Phase3Obstruction.AtlasRate

/-! Declarations formerly in `Connes.Phase3Obstruction.CompassTransfer` that no main theorem uses. -/

/-! Transfer the centered charges as in AtlasTransfer. -/
namespace MIPStar.Connes.Phase3Obstruction.Compass
open Atlas (Section Replica complement)
open Crown Crown.Grid AltPort ConnesSeven FiveSharp Weighted Accel
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
variable {d : ℕ} {D : CMatrix d} {x y c u : UnitaryMatrix d} {a b v h o : ℝ}

variable {r l m z : UnitaryMatrix d} {μ δ ε : ℝ}
open Model (powerChange conjugateMul)

open Atlas (transfer)

section
variable (p : Section D x y a b v h o)
include p

end
theorem copyForward (p : Replica D x y a b v h o μ δ) (dx : disp x D ≤ μ) (dy : disp y D ≤ μ)
    (n i j k : F) :
    WeightedNear D (roll a b v h o j*arc n+o+36*v+126*δ+1154*μ+delta b v h o n j k+a*advance n j k)
      (section19 x y i j k*x^n.val) (section19 x y (i+n) j (k-n*j)) ∧
    WeightedNear D ((axis b v h o+b*center k)*arc n+o+36*v+126*δ+1154*μ)
      (section19 x y i j k*y^n.val) (section19 x y i (j+n) k) := by
  obtain ⟨r,l,m,f,g,t,w⟩ := p
  have s := forward f n i j k
  have e : WeightedNear D (18*(δ+2*μ)) (x^n.val) (ad r (l^n.val)) := by
    rw [ad_pow]
    exact powerChange t dx n
  have e' : WeightedNear D (18*(δ+2*μ)) (y^n.val) (ad r (m^n.val)) := by
    rw [ad_pow,←w]
    exact (WeightedNear.refl _ _).mono (by linarith only [t.pos,g,disp_pos r D])
  exact ⟨(transfer dx dy t w g (disp_digit dx n) e s.1).mono (by linarith),
    (transfer dx dy t w g (disp_digit dy n) e' s.2).mono (by linarith)⟩

end
end MIPStar.Connes.Phase3Obstruction.Compass
