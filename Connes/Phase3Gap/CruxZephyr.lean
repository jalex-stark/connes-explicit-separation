import Connes.Phase3Gap.CruxClaims
import Connes.Phase3Gap.ChiselScale
import Connes.Phase3Gap.Six
import Connes.Phase3Obstruction.ZephyrTest

/-! The numerical profile is fixed before the final implication. -/
namespace MIPStar.Connes.Phase3Gap.CruxZephyr
open Square Crown Braid Crest Crux Phase3Obstruction
noncomputable section
variable {d k : ℕ} {Z T : Rect d k} {η : ℝ}
set_option maxRecDepth 65536
set_option maxHeartbeats 6400000

theorem apply_scaled {L : Fin 24 → U d} {R : Fin 24 → U k}
    (n : 0 < size Z) (q : η ≤ size Z*(tiny 125/385))
    (m : ∀ i, Moves Z η (three i) (L i) (R i))
    (b : Chisel.Claims exactCosts (keep L) (Bound Z η)) : False := by
  have p := tiny_pos 125
  refine Chisel.receive (J:=3092) (K:=123) (W:=2160000)
    (x:=117) (z:=1291) (δ:=tiny 125/385)
    (a:=70) (r:=82) (t:=70) (y:=909) (C:=keep R)
    n q (by positivity) b (m 0) (m 1) (m 2) (m 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro _ D raw sh mo fi ba hd ha
  exact Zephyr.raw raw sh mo fi ba hd ha Zephyr.profile

theorem sharp (a : Attempt Frame.table T η) (ht : size T = 1)
    (q : 315*η ≤ tiny 125) : False := by
  have m := LaneBraid.mirror_all a
  have p := a.pos
  have v := CruxFlags.flags m p (RillBraid.small a)
  have u := CruxFlags.trip p (CruxFlags.pair p v.toLarge)
  have g := Crux.rows m p
  have l : 12247/10000 ≤ size (Cyclic.State a.Z) := by
    have hz : 499999/1000000 ≤ size a.Z := by
      have e : tiny 125 ≤ 1/1000000000 := by norm_num [tiny]
      linarith only [a.frame.concentrated ht,q,e]
    apply (sq_le_sq₀ (by norm_num) (AltPort.rectHSNorm_nonneg _ _)).mp
    rw [Cyclic.State,Six.mass]
    exact le_trans (by norm_num : ((12247:ℝ)/10000)^2 ≤ 6*(499999/1000000)^2)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hz 2) (by norm_num))
  have b := Crux.claims p g u (square p v) (Crux.recover p v m)
  have z := tiny_pos 125
  exact apply_scaled (by linarith only [l])
    (by linarith only [mul_le_mul_of_nonneg_right l z.le,q,p]) g b

#print axioms apply_scaled
#print axioms sharp
end
end MIPStar.Connes.Phase3Gap.CruxZephyr
