module

public import Connes.HingeSeed

@[expose] public section
/-! HINGE §6. Ninety-one extra bits on the rectangular input. -/
namespace MIPStar.Connes.Hinge
open ThomGame.Analysis Crown Weighted Matrix
open Accel (Raw raw_of_weight)
variable {d k m : ℕ} [NeZero d]

theorem seed {B : Base d} {D : CMatrix d} {θ : ℝ}
    (h : Raw B D (2*θ)) (hθ : 0 ≤ θ) (hle : θ ≤ tiny (m+91))
    (hd : IsSelfAdjoint D) (ha : hsNorm D = 1) :
    ∃ P, Schedule B (2^18) P P (9*5) (m/2+40) (m+45+5) (m/2+12+5) ∧
      0 < hsNorm P ∧ disp B.z P ≤ budget (m/2+40) (hsNorm P) := by
  apply ledger_seed h _ hd ha
  · apply (total_price h hd).trans
    have hl := pow_le_pow_left₀ hθ hle 2
    rw [tiny_pow] at hl
    exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans (tiny_mul (by omega))
  · apply le_trans _ (tiny_mul (m:=1) (n:=m+91) (by omega))
    linarith only [hθ,hle]

theorem extract (m g : ℕ) (hm : 64 ≤ m) (hm' : m ≤ 122) (hg : g ≤ m/2)
    (T : Matrix (Fin d) (Fin k) ℂ)
    (u : Fin 27 → UnitaryMatrix d) (v : Fin 27 → UnitaryMatrix k) {θ : ℝ}
    (hθ : 0 ≤ θ) (hle : θ ≤ (1/2:ℝ)^(m+91)) (hT : rectHSNorm 1 T = 1)
    (h : ∀ i, rectHSNorm 1 ((u i).val * T - T * (v i).val) ≤ θ)
    (hw : ∀ i, rectHSNorm 1 (Cut.residual u i * T) ≤ θ) :
    ∃ n : ℕ, NeZero n ∧ ∃ U : Six n, U.Inputs ((1/2:ℝ)^m) ((1/2:ℝ)^g) := by
  obtain ⟨P,h0,hp,hz⟩ := seed (m:=m) (raw_of_weight T u v hθ h hw) hθ hle
    (weight_self T) (weight_unit T hT)
  obtain ⟨_,h1⟩ := h0.all hm hm'
  exact project_schedule h1 hp hz hg (by omega)

#print axioms extract
end MIPStar.Connes.Hinge
