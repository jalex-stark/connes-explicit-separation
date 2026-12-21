import Connes.FoldBack.Kadison
import Connes.Climb.Parameters
import Connes.Ramp.Round
import Connes.Gauge.Clip

/-!
# Removing the intermediate compressions

The comparison map is J² followed on its input side by the j-fold
trace adjoint. Compare its pairing with that of J². Moving the
adjoints one by one onto the fixed reference J²X charges only its
single forward defect at each step.
-/
namespace MIPStar.Connes.FoldBack

open AltPort Gauge
open Ramp (twice defect)
open Refine (Channel)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ} {X Y : CMatrix d} {U : Fin h → UnitaryMatrix d} {β : ℝ}
variable (c : Channel U β)

noncomputable def plain : ℕ → CMatrix d → CMatrix d
  | 0, X => twice c X
  | j+1, X => plain j (c.T X)

theorem pairing [NeZero d] (j : ℕ) (hy : 0 ≤ Y) :
    (normalizedTrace (twice c X * Y)).re - j * (defect c X * hsNorm Y) ≤
      (normalizedTrace (X * plain c j Y)).re := by
  induction j generalizing Y with
  | zero =>
    rw [Nat.cast_zero,zero_mul,sub_zero,plain,twice,twice,
      normalizedTrace_mul_comm _ Y,c.symm_flip Y (c.symm X),
      c.symm_flip X (c.symm Y),normalizedTrace_mul_comm (c.symm Y)]
  | succ j ih =>
    have ht := ih (c.pos' _ hy)
    have he := (le_abs_self _).trans
      (abs_normalizedTrace_pairing_re_le Y (twice c X - c.F (twice c X)))
    rw [hy.isSelfAdjoint.star_eq,normalizedTrace_mul_comm Y,sub_mul,
      normalizedTrace_sub,Complex.sub_re] at he
    have hpair : normalizedTrace (twice c X * c.T Y) = normalizedTrace (c.F (twice c X) * Y) := by
      rw [normalizedTrace_mul_comm (twice c X),← c.pairing,normalizedTrace_mul_comm Y]
    rw [hpair] at ht
    have hz : 0 ≤ defect c X := hsNorm_nonneg _
    have hh := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ((reverse c).hs hy.isSelfAdjoint) hz)
      (Nat.cast_nonneg (α:=ℝ) j)
    rw [plain,Nat.cast_add,Nat.cast_one]
    change _ ≤ hsNorm Y * defect c X at he
    linarith only [ht,he,hh]

end MIPStar.Connes.FoldBack
