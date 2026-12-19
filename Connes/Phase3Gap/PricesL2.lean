import Connes.Phase3Gap.Panels

/-! A different error budget is allowed in each block of a pulse.
The calculations below apply equally to the step and relation errors. -/
namespace MIPStar.Connes.Phase3Gap.Panels
open Square Crest AltPort
noncomputable section
variable {d k a b c t : ℕ} {η : ℝ} {Z : Rect d k}

section
open Arch

theorem twoNorm (r : Phase) {f : Phase → Rect d k} (p : 0 ≤ η) (e : a^2 + b^2 ≤ t^2)
    (h0 : size (f 0) ≤ a*η)
    (h1 : size (f 1) ≤ b*η) :
    size (turn r f) ≤ t*η := by
  apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) (by positivity)).mp
  rw [turn_size,Fin.sum_univ_two]
  have w : (a:ℝ)^2 + (b:ℝ)^2 ≤ (t:ℝ)^2 := by exact_mod_cast e
  have g := mul_le_mul_of_nonneg_right w (sq_nonneg η)
  have b0 := pow_le_pow_left₀ (rectHSNorm_nonneg _ _) h0 2
  have b1 := pow_le_pow_left₀ (rectHSNorm_nonneg _ _) h1 2
  linarith only [g,b0,b1]

theorem twoStep {r : Phase} {f : Phase → U d} {g : Phase → U k}
    (p : 0 ≤ η) (e : a^2 + b^2 ≤ t^2)
    (h0 : Moves Z η a (f 0) (g 0))
    (h1 : Moves Z η b (f 1) (g 1)) :
    Moves (state Z) η t (pulse r f) (pulse r g) := by
  change size (turn r (fun i => (f i).val) * turn 0 (fun _ => Z) -
    turn 0 (fun _ => Z) * turn r (fun i => (g i).val)) ≤ _
  rw [turn_mul,turn_mul,add_zero,zero_add,turn_sub]
  simp only [add_zero]
  exact twoNorm r p e h0 h1

theorem twoAt {f g : Phase → U d}
    (p : 0 ≤ η) (e : a^2 + b^2 ≤ t^2)
    (h0 : Bound Z η a (f 0) (g 0))
    (h1 : Bound Z η b (f 1) (g 1)) :
    Bound (state Z) η t (pulse 0 f) (pulse 0 g) := by
  change size (turn 0 (fun i => (f i).val) * turn 0 (fun _ => Z) -
    turn 0 (fun i => (g i).val) * turn 0 (fun _ => Z)) ≤ _
  rw [turn_mul,turn_mul,add_zero,turn_sub]
  exact twoNorm 0 p e h0 h1

theorem twoOne {f : Phase → U d} (p : 0 ≤ η) (e : a^2 + b^2 ≤ t^2)
    (h0 : Bound Z η a (f 0) 1)
    (h1 : Bound Z η b (f 1) 1) :
    Bound (state Z) η t (pulse 0 f) 1 := by
  rw [← pulse_one]
  exact twoAt p e h0 h1

theorem twoNeg {f : Phase → U d} (p : 0 ≤ η) (e : a^2 + b^2 ≤ t^2)
    (h0 : Bound Z η a (f 0) (-1))
    (h1 : Bound Z η b (f 1) (-1)) :
    Bound (state Z) η t (pulse 0 f) (-1) := by
  rw [← pulse_neg_one]
  exact twoAt p e h0 h1

end

section
open Narrow

theorem threeNorm (r : Phase) {f : Phase → Rect d k} (p : 0 ≤ η) (e : a^2 + b^2 + c^2 ≤ t^2)
    (h0 : size (f 0) ≤ a*η)
    (h1 : size (f 1) ≤ b*η)
    (h2 : size (f 2) ≤ c*η) :
    size (turn r f) ≤ t*η := by
  apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) (by positivity)).mp
  rw [turn_size,Fin.sum_univ_three]
  have w : (a:ℝ)^2 + (b:ℝ)^2 + (c:ℝ)^2 ≤ (t:ℝ)^2 := by exact_mod_cast e
  have g := mul_le_mul_of_nonneg_right w (sq_nonneg η)
  have b0 := pow_le_pow_left₀ (rectHSNorm_nonneg _ _) h0 2
  have b1 := pow_le_pow_left₀ (rectHSNorm_nonneg _ _) h1 2
  have b2 := pow_le_pow_left₀ (rectHSNorm_nonneg _ _) h2 2
  linarith only [g,b0,b1,b2]

theorem threeStep {r : Phase} {f : Phase → U d} {g : Phase → U k}
    (p : 0 ≤ η) (e : a^2 + b^2 + c^2 ≤ t^2)
    (h0 : Moves Z η a (f 0) (g 0))
    (h1 : Moves Z η b (f 1) (g 1))
    (h2 : Moves Z η c (f 2) (g 2)) :
    Moves (state Z) η t (pulse r f) (pulse r g) := by
  change size (turn r (fun i => (f i).val) * turn 0 (fun _ => Z) -
    turn 0 (fun _ => Z) * turn r (fun i => (g i).val)) ≤ _
  rw [turn_mul,turn_mul,add_zero,zero_add,turn_sub]
  simp only [add_zero]
  exact threeNorm r p e h0 h1 h2

theorem threeAt {f g : Phase → U d}
    (p : 0 ≤ η) (e : a^2 + b^2 + c^2 ≤ t^2)
    (h0 : Bound Z η a (f 0) (g 0))
    (h1 : Bound Z η b (f 1) (g 1))
    (h2 : Bound Z η c (f 2) (g 2)) :
    Bound (state Z) η t (pulse 0 f) (pulse 0 g) := by
  change size (turn 0 (fun i => (f i).val) * turn 0 (fun _ => Z) -
    turn 0 (fun i => (g i).val) * turn 0 (fun _ => Z)) ≤ _
  rw [turn_mul,turn_mul,add_zero,turn_sub]
  exact threeNorm 0 p e h0 h1 h2

theorem threeOne {f : Phase → U d} (p : 0 ≤ η) (e : a^2 + b^2 + c^2 ≤ t^2)
    (h0 : Bound Z η a (f 0) 1)
    (h1 : Bound Z η b (f 1) 1)
    (h2 : Bound Z η c (f 2) 1) :
    Bound (state Z) η t (pulse 0 f) 1 := by
  rw [← pulse_one]
  exact threeAt p e h0 h1 h2

theorem threeNeg {f : Phase → U d} (p : 0 ≤ η) (e : a^2 + b^2 + c^2 ≤ t^2)
    (h0 : Bound Z η a (f 0) (-1))
    (h1 : Bound Z η b (f 1) (-1))
    (h2 : Bound Z η c (f 2) (-1)) :
    Bound (state Z) η t (pulse 0 f) (-1) := by
  rw [← pulse_neg_one]
  exact threeAt p e h0 h1 h2

end

#print axioms twoAt
#print axioms threeStep
end
end MIPStar.Connes.Phase3Gap.Panels
