import Connes.Phase3Obstruction.BirchPot

/-! The diluted channel uses the same nine iterations as Ember. At the
slightly weaker shear gap it still fits the squared movement budget. -/
namespace MIPStar.Connes.Phase3Obstruction.Birch
open Crown AltPort Weighted Heat
open Ray (Regular)
open Steep (Bound)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {d : ℕ} [NeZero d] {B : Six d} {δ : ℝ}
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000

theorem paired (g : Control B (9/2*δ) 67) (v₁ : Flint.Shift B.shears (3/5*tiny 67))
    (u₁ : Bound B.powers (5/16*tiny 67)) (gv : Regular B δ) (hd : 2048*δ ≤ tiny 67) :
    Paired (append B.G) (tiny 57) := by
  have p := gv.oa.pos
  have v : Shift B.shears (11/30*tiny 67) := by
    intro X hx
    rw [cost_egy]
    have w : 750*δ ≤ 11/30*tiny 67 := by linarith only [hd,p]
    linarith only [shear gv X hx,pow_le_pow_left₀ (by positivity) w 2]
  refine ⟨Crown.chain (B.channel 5600) 9,Flint.unitChain B 5600 9,Flint.traceChain B 5600 9,
    ⟨(tiny_pos _).le,?_,?_⟩,pairing B⟩
  · intro X hx
    rw [Thermal.coefficient,← cost_egy]
    change hsNorm (X - Crown.chain (B.channel 5600) 9 X) ≤
      256 * Real.sqrt (cost (append B.G) X) + tiny 57
    have b := distance gv hd v u₁ rfl X hx 9
    rw [Nat.cast_ofNat,cost_append] at b
    have hp := tiny_pos 57
    apply (sq_le_sq₀ (hsNorm_nonneg _) (by positivity)).mp
    rw [← tiny_shift 57 10]
    linarith only [b,Real.sq_sqrt (cost_pos (append B.G) X),cost_pos (append B.G) X,
      sq_nonneg (tiny 67),mul_nonneg (Real.sqrt_nonneg (cost (append B.G) X)) (tiny_pos 67).le]
  · intro X hx
    rw [← cost_egy]
    have a := Ember.sweep (r:=56) g v₁ u₁ gv (by linarith only [hd]) rfl (by decide) X hx
    rw [sqrt_append] at a
    change Real.sqrt (cost (append B.G) (Crown.chain (B.channel 5600) 9 X)) ≤ tiny 57
    linarith only [a,tiny_shift 56 1]

#print axioms paired
end MIPStar.Connes.Phase3Obstruction.Birch
