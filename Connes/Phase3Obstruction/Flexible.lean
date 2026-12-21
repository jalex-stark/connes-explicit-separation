import Connes.Phase3Obstruction.Flex

/-!
Adapt SkewMeasure and SkewChart. Each comparison has a power-dependent
price. Only the first moment enters the residual vector estimates.
-/
namespace MIPStar.Connes.Phase3Obstruction
open Crown Crown.Grid ConnesSeven AltPort Residue
noncomputable section
set_option maxHeartbeats 1200000
variable {d : ℕ} {a b x y : UnitaryMatrix d} {X : CMatrix d} {δ : ℝ}

structure Flexible (δ : ℝ) (a b x y : UnitaryMatrix d) (X : CMatrix d) : Prop where
  powers : ∀ n i j k : F,
    hsNorm (act (section19 a b i j k * x ^ n.val) X -
      act (section19 a b (i + n) j (k - n*j)) X) ≤ feeX n*δ ∧
    hsNorm (act (section19 a b i j k * y ^ n.val) X -
      act (section19 a b i (j+n) k) X) ≤ feeY n*δ
  inverse_powers : ∀ n i j k : F,
    hsNorm (act (section19 a b i j k * (x ^ n.val)⁻¹) X -
      act (section19 a b (i - n) j (k + n*j)) X) ≤ feeX n*δ ∧
    hsNorm (act (section19 a b i j k * (y ^ n.val)⁻¹) X -
      act (section19 a b i (j-n) k) X) ≤ feeY n*δ

namespace Flexible

variable (hd : 0 ≤ δ) (p : Flexible δ a b x y X)
include hd p

end Flexible
end
end MIPStar.Connes.Phase3Obstruction
