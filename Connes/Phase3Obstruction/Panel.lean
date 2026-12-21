import Connes.Phase3Obstruction.Start

/-!
A smaller positive charge for the five lamp averages. Keep the separate
errors through the last summation, instead of replacing each panel by
the entire lamp cost. The 10 off-diagonal and 5 diagonal terms below
are the ones used by FiveSharp/Five.lean. The local estimates are from
Accel/LampMean.lean and Accel/MeanTransfer.lean.
-/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Crown.Grid Weighted FiveSharp Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 600000
set_option maxRecDepth 12000
noncomputable section

def off {E : Type*} [Add E] (v : Fin 5 → Fin 5 → E) :=
  (v 0 1 + v 0 2 + (v 0 3 + v 0 4)) +
    (v 1 2 + v 1 3 + (v 1 4 + (v 2 3 + (v 2 4 + v 3 4))))

def diag {E : Type*} [Add E] (v : Fin 5 → Fin 5 → E) :=
  v 0 0 + v 1 1 + (v 2 2 + (v 3 3 + v 4 4))

theorem offPos (v : Fin 5 → Fin 5 → ℝ) (hv : ∀ i j, 0 ≤ v i j) : 0 ≤ off v :=
  add_nonneg
    (add_nonneg (add_nonneg (hv 0 1) (hv 0 2)) (add_nonneg (hv 0 3) (hv 0 4)))
    (add_nonneg (add_nonneg (hv 1 2) (hv 1 3))
      (add_nonneg (hv 1 4) (add_nonneg (hv 2 3) (add_nonneg (hv 2 4) (hv 3 4)))))

end
end MIPStar.Connes.Phase3Obstruction
