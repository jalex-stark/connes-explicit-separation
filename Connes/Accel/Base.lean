import Connes.Accel.Uniform
import Connes.FiveSharp.Final
import Connes.ShearSharp.Final

/-! The original tuple with a single lamp, including the uniform
ready-channel estimates. -/
namespace MIPStar.Connes.Accel
open AltPort Crown
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
variable {d n r : ℕ} [NeZero d] {B : Base d} {δ q : ℝ}

theorem base_motion (B : Base d) (Z : CMatrix d) (hn : n ≤ 2^21) (hq : 0 ≤ q)
    (u : Estimate B.powers n q Z) (v : Estimate B.shears n q Z)
    (w : Estimate B.powers n q (B.middle n Z))
    (o : B.Other (B.middle n Z) (9*(16*q)))
    (p : B.Small (B.smooth n Z) (20*(16*q)) →
      ∀ j, B.Small (act (B.G j)⁻¹ (B.smooth n Z)) (512*(16*q))) :
    Motion B.G q Z (B.smooth n Z) := by
  have rot : disp B.r Z ≤ 6*Real.sqrt (cost B.G Z) :=
    disp_le_sqrt B.G Z 5 (k:=6) (by norm_num) (by norm_num)
  apply combine hn hq u v w rfl (B.smooth_eq n Z) (B.spare Z) rot B.powers_le B.powers_single _ p
  intro a i
  fin_cases i
  · exact .inl (a 0)
  · exact .inl (a 1)
  · exact .inl (a 2)
  · exact .inl (a 3)
  · exact .inl (a 4)
  · exact .inr o.1
  · exact .inr o.2.1
  · exact .inr o.2.2.1
  · exact .inr o.2.2.2

omit [NeZero d] in
theorem Estimate.shear_disp {U : Fin 6 → UnitaryMatrix d} {X : CMatrix d}
    (h : Estimate U n q X) (i : Fin 6) : disp (U i) (heat U n X) ≤ 5*(16*q) :=
  (disp_le_sqrt U _ i (k:=5) (by norm_num) (by norm_num)).trans
    (mul_le_mul_of_nonneg_left h.root (by norm_num))

omit [NeZero d] in
theorem uniform_shear {U : Fin 6 → UnitaryMatrix d} (g : RootSOS.UnsignedLaws U (512*δ))
    (hδ : 0 ≤ δ) (hd : 2^19*δ ≤ q) : Global U q := by
  apply Global.of_weak (ShearSharp.shear_weak_gap _ (by positivity) g) (by norm_num)
  exact pow_le_pow_left₀ (by positivity) (by linarith only [hd]) _

end MIPStar.Connes.Accel
