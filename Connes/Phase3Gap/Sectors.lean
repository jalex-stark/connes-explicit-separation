import Connes.BlockBias.Sector
import Connes.EnergyBlocks

/-! Keep the larger of the two sectors. The parallelogram identity gives
the gain needed to normalize the missing rotation law. -/
namespace MIPStar.Connes.Phase3Gap.Sectors
open BlockBias Square AltPort Matrix
noncomputable section
variable {d k : ℕ} {T : Rect d k} {η : ℝ} {V : U d} {W : U k}

theorem parallelogram (A B : Rect d k) :
    size (A+B)^2 + size (A-B)^2 = 2*size A^2 + 2*size B^2 := by
  simp only [Energy.gram,conjTranspose_add,conjTranspose_sub,Matrix.mul_add,
    Matrix.mul_sub,Matrix.add_mul,Matrix.sub_mul,Matrix.trace_add,Matrix.trace_sub,
    Complex.add_re,Complex.sub_re]
  ring

end
end MIPStar.Connes.Phase3Gap.Sectors
