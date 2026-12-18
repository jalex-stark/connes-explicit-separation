module

public import Connes.Accel.SharpCharge
public import Connes.Accel.Extract

@[expose] public section
/-! Strong weighted extraction with the sharper initial charge. -/
namespace MIPStar.Connes.Accel

open ThomGame.Analysis Crown Weighted Matrix FiveSharp
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {d k m : ℕ} [NeZero d]

theorem raw_of_weight (T : Matrix (Fin d) (Fin k) ℂ)
    (u : Fin 27 → UnitaryMatrix d) (v : Fin 27 → UnitaryMatrix k) {θ : ℝ}
    (hθ : 0 ≤ θ) (h : ∀ i, rectHSNorm 1 ((u i).val * T - T * (v i).val) ≤ θ)
    (hw : ∀ i, rectHSNorm 1 (Cut.residual u i * T) ≤ θ) :
    Raw (first u) (weight T) (2*θ) := by
  have hx (i : Fin 27) : disp (u i) (weight T) ≤ 2*θ :=
    (weight_move _ _ _).trans (mul_le_mul_of_nonneg_left (h i) (by norm_num))
  have hz (i : Fin 41) : WeightedNear (weight T) θ (Crown.read u (words i))
      (target (-1) i) :=
    (weight_test _ (Cut.residual u i)).le.trans (hw i)
  apply decode _ hx
  rw [show (6:ℝ)*(2*θ) = 12*θ by ring]
  exact ⟨fun i => (hx i).trans (by linarith only [hθ]), read_rows (weight_self T) hx hz⟩

theorem sharp_seed {B : Base d} {D : CMatrix d} {θ : ℝ}
    (h : Raw B D (2*θ)) (hθ : 0 ≤ θ) (hle : θ ≤ tiny (m+135))
    (hd : IsSelfAdjoint D) (ha : hsNorm D = 1) :
    ∃ P, Stage B (2^21) P P (512*10) (m/2+40) (m+69+10) (m/2+12+10) ∧
      0 < hsNorm P ∧ disp B.z P ≤ budget (m/2+40) (hsNorm P) := by
  apply seed h.basic _ hd ha
  · apply (h.charge_bound hd).trans
    have hl := pow_le_pow_left₀ hθ hle 2
    rw [tiny_pow] at hl
    exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans (tiny_mul (by omega))
  · apply le_trans _ (tiny_mul (m:=15) (n:=m+135) (by omega))
    linarith only [hθ,hle]

theorem extract_sharp (m g : ℕ) (hm : 64 ≤ m) (hm' : m ≤ 2000) (hg : g ≤ m/2)
    (T : Matrix (Fin d) (Fin k) ℂ)
    (u : Fin 27 → UnitaryMatrix d) (v : Fin 27 → UnitaryMatrix k) {θ : ℝ}
    (hθ : 0 ≤ θ) (hle : θ ≤ (1/2:ℝ)^(m+135)) (hT : rectHSNorm 1 T = 1)
    (h : ∀ i, rectHSNorm 1 ((u i).val * T - T * (v i).val) ≤ θ)
    (hw : ∀ i, rectHSNorm 1 (Cut.residual u i * T) ≤ θ) :
    ∃ n : ℕ, NeZero n ∧ ∃ U : Six n, U.Inputs ((1/2:ℝ)^m) ((1/2:ℝ)^g) := by
  obtain ⟨P,h0,hp,hz⟩ := sharp_seed (m:=m) (raw_of_weight T u v hθ h hw) hθ hle
    (weight_self T) (weight_unit T hT)
  obtain ⟨_,h1⟩ := adaptive_rounds h0 hm hm'
  exact project_stage h1 hp hz hg (by omega)

#print axioms extract_sharp
end MIPStar.Connes.Accel
