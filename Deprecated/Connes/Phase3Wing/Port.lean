import Connes.Phase3Wing.Port
import Deprecated.Connes.BlockWing.Stage
import Deprecated.Connes.Prism.Sound

/-! Declarations formerly in `Connes.Phase3Wing.Port` that no main theorem uses. -/

/-! Reprice the mirror of an activated comparison in a rectangular
game. The signed anticommutator is twice the error in the polynomial
identity. Keep this factor when transferring it to the two ports. -/
namespace MIPStar.Connes.Phase3Wing
open Matrix AltPort Square Trit Clip Cross Prism BlockWing
noncomputable section
variable {d k l w n t : ℕ} {δ a : ℝ} {T : Rect d k} {Q : Clip.Bits w k}
  {X : Fin l → Obs d} {s : Scheme l w} {f : Plan l w}
set_option maxHeartbeats 1800000

def tolerance (t : ℕ) (δ : ℝ) := 516*δ+4*price δ (budget t)

theorem release (v : valid s f = true) (e : Layer s f n T X Q δ)
    (o : Opposed f T X δ) (c : StepTest s f n t) {y : Fin w} {i j : Fin l} {p q : K}
    (a : f y = Lens.pair i j p q (n+1)) :
    Square.Close (tolerance t δ) (weight (active (X i)+active (X j))*T) T := by
  have b (u : Fin l) : (f (s u).key.1).stage ≤ n :=
    (valid.base v u).le.trans (Nat.zero_le _)
  obtain ⟨g,h⟩ := Layer.obtain_model v e _ (b i)
  have m := c g h ⟨standin_raw v e _,o⟩ _ _ _ _ _ a
  have z := right_anti (s i).key (s j).key m
  simp only [Clip.read,standin,if_pos (b i),if_pos (b j)] at z
  have x := weight_transfer (active_proj (X i)) (active_proj (X j))
    (Clip.proj Q (s i).key) (Clip.proj Q (s j).key) (e.raw i).key (e.raw j).key
  refine (x.trans z).mono ?_
  unfold tolerance
  linarith

theorem enough (t : ℕ) (h : 0 ≤ δ) :
    720*δ+tolerance t δ/10 ≤ 2^(t+17)*δ := by
  have z := price_width δ t
  rw [width,show 27+t=t+17+10 by omega,pow_add _ _ 10,
    mul_right_comm (2^(t+17) : ℝ)] at z
  have le : (2:ℝ)^17*δ ≤ 2^(t+17)*δ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) h
  unfold tolerance
  linarith only [z,le,h]

end
end MIPStar.Connes.Phase3Wing
