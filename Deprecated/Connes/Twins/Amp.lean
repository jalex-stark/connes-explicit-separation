import Connes.Twins.Amp

/-! Declarations formerly in `Connes.Twins.Amp` that no main theorem uses. -/

/-! FINITE2 §5, contractivity of the amplified channel. Every matrix level
of the amplification is a permutation of a larger matrix level of the
original channel. The proof uses only complete positivity and unitality. -/

namespace MIPStar.Connes.Twins

open AltPort Matrix
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d n : ℕ}

theorem block_assemble (Z : Fin n → Fin n → CMatrix d) (i j : Fin n) :
    block (assemble Z) i j = Z i j := rfl

theorem assemble_block (Z : Full n d) : assemble (block Z) = Z := rfl

end MIPStar.Connes.Twins
