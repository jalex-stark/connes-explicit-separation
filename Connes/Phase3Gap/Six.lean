import Connes.Arch.Read
import Connes.CrestWalks
import Connes.SaberSeal
import Connes.Braid.FrameCycles
import Connes.EnergyBlocks

/-! Price the residuals and the generator matches separately, then use the
norm of all six copies of the distinguished corner in the denominator. -/
namespace MIPStar.Connes.Phase3Gap.Six
open Square AltPort Finset Matrix Crown
noncomputable section
variable {d k n m r : ℕ} {ε η : ℝ} {Z T : Rect d k} {c : Board n m}
set_option maxHeartbeats 2200000
set_option maxRecDepth 16384

theorem mass (Z : Rect d k) :
    size (Narrow.state (Arch.state Z))^2 = 6 * size Z^2 := by
  simp only [Narrow.state,Narrow.turn_size,Arch.state,Arch.turn_size,
    Finset.sum_const,card_univ,Narrow.Phase,Arch.Phase,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat]
  ring

theorem lower (h : 31/64 ≤ size Z) :
    7/6 ≤ size (Narrow.state (Arch.state Z)) := by
  apply (sq_le_sq₀ (by norm_num) (rectHSNorm_nonneg _ _)).mp
  rw [mass]
  exact le_trans (by norm_num : ((7:ℝ)/6)^2 ≤ 6*(31/64)^2)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h 2) (by norm_num))

theorem normalize {u : Fin 27 → U d} {v : Fin 27 → U k}
    (z : 7/6 ≤ size Z) (h : ∀ i, Step η Z Z (u i) (v i))
    (w : ∀ i : Fin 41, AtVec Z η (read u (words i)) (target (-1) i))
    (q : η ≤ 7/6 * tiny r) : Witness (tiny r) := by
  have p : 0 < size Z := by linarith
  let a : ℂ := ((size Z)⁻¹ : ℝ)
  have j : ‖a‖ = (size Z)⁻¹ := by
    rw [show a = (((size Z)⁻¹ : ℝ) : ℂ) from rfl, Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p)]
  have l : ‖a‖ * η ≤ tiny r := by
    rw [j,inv_mul_le_iff₀ p]
    exact q.trans (mul_le_mul_of_nonneg_right z (tiny_pos _).le)
  refine ⟨d,k,a • Z,u,v,?_,?_,?_⟩
  · rw [rectHSNorm_smul,j]
    exact inv_mul_cancel₀ p.ne'
  · exact fun i => ((h i).scale a).mono l
  · intro i
    rw [Matrix.sub_mul]
    exact ((w i).scale a).mono l

#print axioms mass
end
end MIPStar.Connes.Phase3Gap.Six
