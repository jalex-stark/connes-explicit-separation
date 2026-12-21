import Connes.CrownHS

/-! FINITE2 §2. Use the average of the nineteen nonnegative powers and of their
adjoints. The two orientations are exact translations on the finite grid. -/
namespace MIPStar.Connes.Crown

open Grid AltPort
noncomputable section
variable {d : ℕ} {x y : UnitaryMatrix d} {δ : ℝ}

/-- Symmetrized cyclic mean. It is self-adjoint even without an exact order law. -/
def cyclic (x : UnitaryMatrix d) (X : CMatrix d) :=
  (1/2 : ℝ) • (avg (fun n => act (x^n.val) X) + avg (fun n => act (x^n.val)⁻¹ X))

/-- Cyclic Laplacian. -/
def loss (x : UnitaryMatrix d) (X : CMatrix d) := X - cyclic x X

/-- Isometry into the space of arrays. -/
def lift19 (x y : UnitaryMatrix d) (X : CMatrix d) (i j k : F) := act (section19 x y i j k) X

theorem hs_minus (X Y : CMatrix d) : hsNorm (X-Y) ≤ hsNorm X + hsNorm Y := by
  simpa only [sub_eq_add_neg, hsNorm_neg] using hsNorm_add_le X (-Y)

theorem halfsum {A B : CMatrix d} {r : ℝ} (a : hsNorm A ≤ r) (b : hsNorm B ≤ r) :
    hsNorm ((1/2 : ℝ) • (A+B)) ≤ r := by
  rw [hs_scale, abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
  linarith [hsNorm_add_le A B]

theorem halfsum_sub {A B C : CMatrix d} {r : ℝ}
    (a : hsNorm (A-C) ≤ r) (b : hsNorm (B-C) ≤ r) :
    hsNorm ((1/2 : ℝ) • (A+B) - C) ≤ r := by
  rw [show (1/2 : ℝ) • (A+B) - C = (1/2 : ℝ) • (A-C+(B-C)) by module]
  exact halfsum a b

namespace Grid.Local

variable (p : Local δ x y)
include p

end Grid.Local

end
end MIPStar.Connes.Crown
