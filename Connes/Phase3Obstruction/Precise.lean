import Connes.Phase3Obstruction.Firm
import Connes.Phase3Obstruction.Pump
import Connes.Phase3Obstruction.Meter
import Connes.Phase3Obstruction.Levels
import Connes.Phase3Obstruction.Shade
import Connes.Phase3Obstruction.Short
import Connes.Phase3Obstruction.Rate
import Connes.Phase3Obstruction.Fund
import Connes.Phase3Obstruction.Start
import Connes.Phase3Obstruction.Stage

/-!
Retain Cut.weighted_comm's square root of two. The row encoding
below follows the generated arithmetic of Weighted/Rows.lean,
with a tighter last-letter argument. In a test x*y⁻¹ ≈ 1,
first bound the displacement of x*y⁻¹ and then append y.
-/
namespace MIPStar.Connes.Phase3Obstruction
open ConnesSeven Crown AltPort FiveSharp Weighted Accel
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {d : ℕ}

theorem lastLetter {D : CMatrix d} {x y : UnitaryMatrix d} {e : ℝ}
    (hd : IsSelfAdjoint D) (h : WeightedNear D e (x*y⁻¹) 1)
    (hy : disp y D ≤ 2*e) : Measured D (6*e) x y := by
  have p := h.pos
  have t := (show Pass D e (x*y⁻¹,1) from h).disp hd
  change disp (x*y⁻¹) D ≤ disp 1 D + 2*e at t
  rw [disp_one] at t
  have k := disp_mul (x*y⁻¹) y D
  rw [inv_mul_cancel_right] at k
  have j := h.right y
  rw [inv_mul_cancel_right,one_mul] at j
  exact ⟨j.mono (by linarith only [p,hy]),by linarith only [p,hy,t,k],by linarith only [p,hy]⟩

set_option maxHeartbeats 1600000 in
theorem preciseRows {X : Fin 27 → UnitaryMatrix d} {ε : ℝ}
    {D : CMatrix d} (hD : IsSelfAdjoint D)
    (hx : ∀ i, disp (X i) D ≤ 2*ε)
    (h : ∀ i, WeightedNear D ε (Crown.read X (words i)) (target (-1) i)) :
    Rows (Measured D (6*ε)) X (-1) := by
  have simple {x y : UnitaryMatrix d} (g : WeightedNear D ε x y) (hy : disp y D = 0) :
      Measured D (6*ε) x y := by
    have t := (show Pass D ε (x,y) from g).disp hD
    change disp x D ≤ disp y D + 2*ε at t
    exact ⟨g.mono (by linarith only [g.pos]),by linarith only [hy,t,g.pos],by linarith only [hy,g.pos]⟩
  constructor
  · have g : WeightedNear D ε (1 * (X 3) * (X 0) * (X 3)⁻¹ * (X 4)⁻¹) 1 := h 0
    rw [one_mul, ← ad] at g
    exact lastLetter hD g (hx _)
  · have g : WeightedNear D ε (1 * (X 3) * (X 4) * (X 3)⁻¹ * (X 5)⁻¹) 1 := h 1
    rw [one_mul, ← ad] at g
    exact lastLetter hD g (hx _)
  · have g : WeightedNear D ε (1 * (X 3) * (X 3) * (X 3) * (X 12)⁻¹) 1 := h 2
    rw [one_mul, ← pow_two, ← pow_succ] at g
    exact lastLetter hD g (hx _)
  · have g : WeightedNear D ε (1 * (X 12) * (X 0) * (X 12)⁻¹ * (X 0)⁻¹) 1 := h 3
    rw [one_mul, ← formula] at g
    exact simple g (disp_one D)
  · have g : WeightedNear D ε (1 * (X 12) * (X 1) * (X 12)⁻¹ * (X 1)⁻¹) 1 := h 4
    rw [one_mul, ← formula] at g
    exact simple g (disp_one D)
  · have g : WeightedNear D ε (1 * (X 1) * (X 5) * (X 1)⁻¹ * (X 6)⁻¹) 1 := h 5
    rw [one_mul, ← ad] at g
    exact lastLetter hD g (hx _)
  · have g : WeightedNear D ε (1 * (X 1)⁻¹ * (X 5) * (X 1) * (X 7)⁻¹) 1 := h 6
    rw [one_mul] at g
    rw [ad, inv_inv]
    exact lastLetter hD g (hx _)
  · have g : WeightedNear D ε (1 * (X 1) * (X 2) * (X 1)⁻¹ * (X 8)⁻¹) 1 := h 7
    rw [one_mul, ← ad] at g
    exact lastLetter hD g (hx _)
  · have g : WeightedNear D ε (1 * (X 1)⁻¹ * (X 2) * (X 1) * (X 9)⁻¹) 1 := h 8
    rw [one_mul] at g
    rw [ad, inv_inv]
    exact lastLetter hD g (hx _)
  · have g : WeightedNear D ε (1 * (X 0) * (X 0) * (X 0) * (X 19)⁻¹) 1 := h 9
    rw [one_mul, ← pow_two, ← pow_succ] at g
    exact lastLetter hD g (hx _)
  · have g : WeightedNear D ε (1 * (X 19) * (X 19) * (X 20)⁻¹) 1 := h 10
    rw [one_mul] at g
    exact lastLetter hD g (hx _)
  · have g : WeightedNear D ε (1 * (X 20) * (X 20) * (X 20) * (X 0)) 1 := h 11
    rw [one_mul, ← pow_two, ← pow_succ] at g
    exact simple g (disp_one D)
  · have g : WeightedNear D ε (1 * (X 1) * (X 1) * (X 1)) 1 := h 12
    rw [one_mul, ← pow_two, ← pow_succ] at g
    exact simple g (disp_one D)
  · have g : WeightedNear D ε (1 * (X 1) * (X 0) * (X 1)⁻¹ * (X 0)⁻¹) 1 := h 13
    rw [one_mul, ← formula] at g
    exact simple g (disp_one D)
  · have g : WeightedNear D ε (1 * (X 1) * (X 4) * (X 1)⁻¹ * (X 4)⁻¹) 1 := h 14
    rw [one_mul, ← formula] at g
    exact simple g (disp_one D)
  · have g : WeightedNear D ε (1 * (X 5) * (X 6) * (X 5)⁻¹ * (X 6)⁻¹) 1 := h 15
    rw [one_mul, ← formula] at g
    exact simple g (disp_one D)
  · have g : WeightedNear D ε (1 * (X 4) * (X 0) * (X 21)⁻¹) 1 := h 16
    rw [one_mul] at g
    exact lastLetter hD g (hx _)
  · have g : WeightedNear D ε (1 * (X 0) * (X 4) * (X 21)⁻¹ * (X 13)⁻¹) 1 := h 17
    rw [one_mul] at g
    exact lastLetter hD g (hx _)
  · have g : WeightedNear D ε (1 * (X 13) * (X 0) * (X 13)⁻¹ * (X 0)⁻¹) 1 := h 18
    rw [one_mul, ← formula] at g
    exact simple g (disp_one D)
  · have g : WeightedNear D ε (1 * (X 13) * (X 4) * (X 13)⁻¹ * (X 4)⁻¹) 1 := h 19
    rw [one_mul, ← formula] at g
    exact simple g (disp_one D)
  · have g : WeightedNear D ε (1 * (X 8) * (X 2) * (X 22)⁻¹) 1 := h 20
    rw [one_mul] at g
    exact lastLetter hD g (hx _)
  · have g : WeightedNear D ε (1 * (X 2) * (X 8) * (X 22)⁻¹ * (X 10)⁻¹) 1 := h 21
    rw [one_mul] at g
    exact lastLetter hD g (hx _)
  · have g : WeightedNear D ε (1 * (X 9) * (X 8) * (X 23)⁻¹) 1 := h 22
    rw [one_mul] at g
    exact lastLetter hD g (hx _)
  · have g : WeightedNear D ε (1 * (X 8) * (X 9) * (X 23)⁻¹ * (X 11)⁻¹) 1 := h 23
    rw [one_mul] at g
    exact lastLetter hD g (hx _)
  · have g : WeightedNear D ε (1 * (X 10) * (X 11) * (X 24)⁻¹) 1 := h 24
    rw [one_mul] at g
    exact lastLetter hD g (hx _)
  · have g : WeightedNear D ε (1 * (X 11) * (X 10) * (X 24)⁻¹ * (X 8)⁻¹) 1 := h 25
    rw [one_mul] at g
    exact lastLetter hD g (hx _)
  · have g : WeightedNear D ε (1 * (X 2) * (X 10) * (X 2)⁻¹ * (X 10)⁻¹) 1 := h 26
    rw [one_mul, ← formula] at g
    exact simple g (disp_one D)
  · have g : WeightedNear D ε (1 * (X 8) * (X 10) * (X 8)⁻¹ * (X 10)⁻¹) 1 := h 27
    rw [one_mul, ← formula] at g
    exact simple g (disp_one D)
  · have g : WeightedNear D ε (1 * (X 2) * (X 0) * (X 2)⁻¹ * (X 0)⁻¹) 1 := h 28
    rw [one_mul, ← formula] at g
    exact simple g (disp_one D)
  · have g : WeightedNear D ε (1 * (X 2) * (X 4) * (X 2)⁻¹ * (X 4)⁻¹) 1 := h 29
    rw [one_mul, ← formula] at g
    exact simple g (disp_one D)
  · have g : WeightedNear D ε (1 * (X 2) * (X 5) * (X 2)⁻¹ * (X 5)⁻¹) 1 := h 30
    rw [one_mul, ← formula] at g
    exact simple g (disp_one D)
  · have g : WeightedNear D ε (1 * (X 2) * (X 7) * (X 2)⁻¹ * (X 7)⁻¹) 1 := h 31
    rw [one_mul, ← formula] at g
    exact simple g (disp_one D)
  · have g : WeightedNear D ε (1 * (X 2) * (X 6) * (X 2)⁻¹ * (X 17)⁻¹) 1 := h 32
    rw [one_mul, ← ad] at g
    exact lastLetter hD g (hx _)
  · have g : WeightedNear D ε (1 * (X 3)⁻¹ * (X 13) * (X 3) * (X 14)⁻¹) 1 := h 33
    rw [one_mul] at g
    rw [ad, inv_inv]
    exact lastLetter hD g (hx _)
  · have g : WeightedNear D ε (1 * (X 6) * (X 4) * (X 26)⁻¹) 1 := h 34
    rw [one_mul] at g
    exact lastLetter hD g (hx _)
  · have g : WeightedNear D ε (1 * (X 4) * (X 6) * (X 26)⁻¹ * (X 15)⁻¹) 1 := h 35
    rw [one_mul] at g
    exact lastLetter hD g (hx _)
  · have g : WeightedNear D ε (1 * (X 15) * (X 14) * (X 25)⁻¹) 1 := h 36
    rw [one_mul] at g
    exact lastLetter hD g (hx _)
  · have g : WeightedNear D ε (1 * (X 14) * (X 15) * (X 25)⁻¹ * (X 17)⁻¹) 1 := h 37
    rw [one_mul] at g
    exact lastLetter hD g (hx _)
  · have g : WeightedNear D ε (1 * (X 2) * (X 12) * (X 2)⁻¹ * (X 16)⁻¹) 1 := h 38
    rw [one_mul, ← ad] at g
    exact lastLetter hD g (hx _)
  · have g : WeightedNear D ε (1 * (X 6) * (X 16) * (X 6)⁻¹ * (X 18)⁻¹) 1 := h 39
    rw [one_mul, ← ad] at g
    exact lastLetter hD g (hx _)
  · have g : WeightedNear D ε (1 * (X 18) * (X 16) * (X 18)⁻¹ * (X 16)⁻¹) (-1) := h 40
    rw [one_mul, ← formula] at g
    exact simple g (disp_neg_one D)

theorem rawPrecise {k : ℕ} [NeZero d] (T : Matrix (Fin d) (Fin k) ℂ)
    (u : Fin 27 → UnitaryMatrix d) (v : Fin 27 → UnitaryMatrix k) {θ : ℝ}
    (hθ : 0 ≤ θ) (h : ∀ i, rectHSNorm 1 ((u i).val * T - T * (v i).val) ≤ θ)
    (hw : ∀ i, rectHSNorm 1 (Cut.residual u i * T) ≤ θ) :
    Raw (first u) (weight T) (2*(71/100*θ)) := by
  have hx (i : Fin 27) : disp (u i) (weight T) ≤ 2*(71/100*θ) := by
    rw [disp_eq, hsNorm_sub_comm, weight, smul_mul_assoc, mul_smul_comm, ← smul_sub,scale_raw]
    apply (Cut.weighted_comm T (u i) (v i)).trans
    have t : Real.sqrt 2 ≤ 142/100 := by rw [Real.sqrt_le_iff]; norm_num
    exact (mul_le_mul t (h i) (rectHSNorm_nonneg _ _) (by norm_num)).trans_eq (by ring)
  have hz (i : Fin 41) : WeightedNear (weight T) (2*(71/100*θ)) (Crown.read u (words i))
      (target (-1) i) :=
    ((weight_test _ (Cut.residual u i)).le.trans (hw i)).trans (by linarith only [hθ])
  apply Accel.decode _ hx
  exact ⟨fun i => (hx i).trans (by linarith only [hθ]),
    preciseRows (weight_self T) (fun i => (hx i).trans (by linarith only [hθ])) hz⟩

#print axioms rawPrecise
end MIPStar.Connes.Phase3Obstruction
