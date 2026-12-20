import Connes.Phase3Obstruction.SundialPotential
import Connes.Phase3Obstruction.SundialSweep

/-! Pair the diluted full tuple with the variable-time channel.
The path bound still fits after charging four times the energy. -/
namespace MIPStar.Connes.Phase3Obstruction.Sundial
open Crown AltPort Weighted Heat
open Birch (append cost_append sqrt_append)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {d : ℕ} [NeZero d] {B : Six d} {δ : ℝ}
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

theorem paired (g : Ray.Regular B δ) (hd : 1024*δ ≤ tiny 67)
    (gl : Steep.Bound B.powers (5/16*tiny 67)) :
    Paired (append B.G) (tiny 57) := by
  refine ⟨tape B days,unitTape B days,traceTape B days,
    ⟨(tiny_pos _).le,?_,?_⟩,pairing B⟩
  · intro X hx
    rw [Thermal.coefficient,← cost_egy]
    change hsNorm (X - tape B days X) ≤ 256*Real.sqrt (cost (append B.G) X)+tiny 57
    have b := distance g hd gl X hx days
    rw [count,budget,Nat.cast_ofNat,Nat.cast_ofNat,cost_append] at b
    have hp := tiny_pos 57
    apply (sq_le_sq₀ (hsNorm_nonneg _) (by positivity)).mp
    rw [← tiny_shift 57 10]
    linarith only [b,Real.sq_sqrt (cost_pos (append B.G) X),cost_pos (append B.G) X,
      sq_nonneg (tiny 67),mul_nonneg (Real.sqrt_nonneg (cost (append B.G) X)) (tiny_pos 67).le]
  · intro X hx
    rw [← cost_egy]
    have a := sweep g hd gl X hx
    rw [sqrt_append] at a
    change Real.sqrt (cost (append B.G) (tape B days X)) ≤ tiny 57
    linarith only [a,tiny_shift 56 1]

omit [NeZero d] in
theorem restore (p : Paired (append B.G) (tiny 57)) : Thermal.Ready B.G (tiny 56) := by
  obtain ⟨F,h1,ht,⟨_,a,b⟩,_⟩ := p
  refine ⟨F,h1,ht,⟨(tiny_pos _).le,?_,?_⟩⟩
  · intro X hx
    have c := a X hx
    rw [Thermal.coefficient,←cost_egy] at c
    rw [Thermal.coefficient,←cost_egy,sqrt_append]
    linarith only [c,Real.sqrt_nonneg (cost (append B.G) X),tiny_anti (show 56 ≤ 57 by decide)]
  · intro X hx
    have c := b X hx
    rw [←cost_egy] at c
    rw [←cost_egy,sqrt_append]
    linarith only [c,tiny_shift 56 1]

#print axioms paired
#print axioms restore
end MIPStar.Connes.Phase3Obstruction.Sundial
