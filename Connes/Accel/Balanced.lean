module

public import Connes.Accel.LedgerSeed

@[expose] public section
/-! Weighted extraction using mean square prices on every heat path. -/
namespace MIPStar.Connes.Accel
open ThomGame.Analysis Crown Weighted Matrix
variable {d k m : ℕ} [NeZero d]

theorem balanced_seed {B : Base d} {D : CMatrix d} {θ : ℝ}
    (h : Raw B D (2*θ)) (hθ : 0 ≤ θ) (hle : θ ≤ tiny (m+115))
    (hd : IsSelfAdjoint D) (ha : hsNorm D = 1) :
    ∃ P, Schedule B (2^21) P P (512*10) (m/2+40) (m+59+10) (m/2+12+10) ∧
      0 < hsNorm P ∧ disp B.z P ≤ budget (m/2+40) (hsNorm P) := by
  apply ledger_seed h.basic _ hd ha
  · apply (h.invoice_bound hd).trans
    have hl := pow_le_pow_left₀ hθ hle 2
    rw [tiny_pow] at hl
    exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans (tiny_mul (by omega))
  · apply le_trans _ (tiny_mul (m:=15) (n:=m+115) (by omega))
    linarith only [hθ,hle]

theorem extract_balanced (m g : ℕ) (hm : 64 ≤ m) (hm' : m ≤ 2000) (hg : g ≤ m/2)
    (T : Matrix (Fin d) (Fin k) ℂ)
    (u : Fin 27 → UnitaryMatrix d) (v : Fin 27 → UnitaryMatrix k) {θ : ℝ}
    (hθ : 0 ≤ θ) (hle : θ ≤ (1/2:ℝ)^(m+115)) (hT : rectHSNorm 1 T = 1)
    (h : ∀ i, rectHSNorm 1 ((u i).val * T - T * (v i).val) ≤ θ)
    (hw : ∀ i, rectHSNorm 1 (Cut.residual u i * T) ≤ θ) :
    ∃ n : ℕ, NeZero n ∧ ∃ U : Six n, U.Inputs ((1/2:ℝ)^m) ((1/2:ℝ)^g) := by
  obtain ⟨P,h0,hp,hz⟩ := balanced_seed (m:=m) (raw_of_weight T u v hθ h hw) hθ hle
    (weight_self T) (weight_unit T hT)
  obtain ⟨_,h1⟩ := h0.all hm hm'
  exact project_schedule h1 hp hz hg (by omega)

#print axioms extract_balanced
end MIPStar.Connes.Accel
