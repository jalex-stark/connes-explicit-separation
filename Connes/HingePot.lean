module

public import Connes.HingeTest

@[expose] public section
/-! HINGE §2. The four extra paths cost one conjugation each, whose
displacement on the initial weight is known without rounding. -/
namespace MIPStar.Connes.Hinge
open ThomGame.Analysis Crown Weighted Accel
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {d n k i : ℕ} {X D : CMatrix d} {B : Base d}

theorem pot_eq (D X : CMatrix d) :
    pot D X = 2*hsNorm (X-D)^2 + hsNorm D^2 - hsNorm X^2 := by
  rw [pot,← metric_self (X-D),Form.sub,Form.sub',Form.sub',metric_self,
    metric_self,(metric d).flip D X]
  ring

theorem pot_act (x : UnitaryMatrix d) (D X : CMatrix d) (hx : hsNorm X ≤ hsNorm D) :
    pot D (act x X) ≤ 2*pot D X + 4*disp x D^2 := by
  have h := triangle (act x X) (act x D) D
  rw [← map_sub,act_norm] at h
  have e := pow_le_pow_left₀ (hsNorm_nonneg _) h 2
  rw [pot_eq,pot_eq,act_norm,disp]
  linarith only [e,sq_nonneg (hsNorm (X-D) - hsNorm (act x D-D)),
    pow_le_pow_left₀ (hsNorm_nonneg _) hx 2]

theorem mixed_probe (B : Base d) (n i : ℕ) (j : Fin 4) (t : Fin (n+1)) :
    Mixed (probeAt B n i j t) := by
  have m : Mixed (act (out B j)) := fun _ _ h => h _
  exact ((mixed_lazy B.powers).pow t.val).mul (m.mul ((mixed_block _ _).pow _))

theorem bill_pos (B : Base d) (D : CMatrix d) (n : ℕ) : 0 ≤ bill B D n := by
  have h := cost_pos B.powers D
  have a := cost_pos B.shears D
  unfold bill
  positivity

variable [NeZero d]

theorem pot_probe (hi : i ≤ k) (B : Base d) (D : CMatrix d) (j : Fin 4) (t : Fin (n+1)) :
    pot D (probeAt B n i j t D) ≤
      (2*k+1:ℝ)*bill B D n + 4*disp (out B j) D^2 := by
  let X := (Weighted.block B n ^ i) D
  have a := pot_act (out B j) D X (((sound_block B n).pow i).hs _)
  have u := (pot_blocks B D n i).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (bill_pos _ _ _))
  have b := pot_track B D (act (out B j) X) (1,t)
  change pot D (probeAt B n i j t D) ≤ pot D (act (out B j) X)+bill B D n at b
  change pot D X ≤ _ at u
  linarith only [u,a,b]

#print axioms mixed_probe
#print axioms pot_probe
end MIPStar.Connes.Hinge
