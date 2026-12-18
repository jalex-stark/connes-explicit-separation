module

public import Connes.Binary.Effects
public import Connes.Binary.Literals

@[expose] public section
/-! Assign arbitrary POVM effects and amplitudes to literals. The positive
defects are necessary since the two amplitudes need not be orthogonal. -/
namespace MIPStar.Connes.Binary

open scoped InnerProductSpace
noncomputable section

variable {X Y : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : CoStrategy X Y (Fin 2) (Fin 2) H)

/-- POVM effect attached to a literal on either side. -/
def effect : Literal X Y → H →L[ℂ] H
  | .inl (x,a) => S.alice x a
  | .inr (y,b) => S.bob y b

theorem effect_pos (i) : (effect S i).IsPositive := by
  rcases i with ⟨x,a⟩ | ⟨y,b⟩
  · exact S.alice_pos x a
  · exact S.bob_pos y b

theorem effect_sum (i) : effect S i + effect S (bar i) = 1 := by
  rcases i with ⟨x,a⟩ | ⟨y,b⟩
  · have h := S.alice_sum x
    rw [Fin.sum_univ_two] at h
    fin_cases a
    · exact h
    · rw [add_comm]
      exact h
  · have h := S.bob_sum y
    rw [Fin.sum_univ_two] at h
    fin_cases b
    · exact h
    · rw [add_comm]
      exact h

/-- Literal amplitude. -/
def amp (i) := effect S i S.ψ

theorem amp_sum (i) : amp S i + amp S (bar i) = S.ψ := by
  rw [amp,amp,← _root_.add_apply,effect_sum]
  rfl

/-- The overlap lost by treating an effect as though it were a projection. -/
def defect (i) := (⟪amp S i,amp S (bar i)⟫_ℂ).re

theorem defect_nonneg (i) : 0 ≤ defect S i :=
  complement_nonneg (effect_pos S i) (effect_pos S (bar i)) (effect_sum S i) S.ψ

theorem defect_bar (i) : defect S (bar i) = defect S i := by
  rw [defect, bar_bar, re_symm]
  rfl

/-- Probability of a literal. -/
def prob (i) := ‖amp S i‖^2 + defect S i

theorem prob_split (i j) : prob S i =
    (⟪amp S i,amp S j⟫_ℂ).re + (⟪amp S i,amp S (bar j)⟫_ℂ).re := by
  have self : (⟪amp S i,amp S i⟫_ℂ).re = ‖amp S i‖^2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [prob,← self,defect]
  simp only [← Complex.add_re,← inner_add_right,amp_sum]

/-- Squared amplitude separation plus both measurement defects. -/
def energy (i j) := ‖amp S i - amp S j‖^2 + defect S i + defect S j

theorem energy_nonneg (i j) : 0 ≤ energy S i j :=
  add_nonneg (add_nonneg (sq_nonneg _) (defect_nonneg S i)) (defect_nonneg S j)

theorem energy_eq (i j) :
    energy S i j = prob S j - prob S i + 2 * (⟪amp S i,amp S (bar j)⟫_ℂ).re := by
  have he : ‖amp S i - amp S j‖^2 =
      ‖amp S i‖^2 - 2 * (⟪amp S i,amp S j⟫_ℂ).re + ‖amp S j‖^2 :=
    norm_sub_sq (𝕜 := ℂ) _ _
  have hp := prob_split S i j
  unfold energy prob at *
  linarith only [he,hp]

/-- The energy from a literal to its negation is uniformly positive. -/
theorem energy_bar (i) : 1/2 ≤ energy S i (bar i) := by
  have ha : ‖amp S i + amp S (bar i)‖^2 =
      ‖amp S i‖^2 + 2 * defect S i + ‖amp S (bar i)‖^2 :=
    norm_add_sq (𝕜 := ℂ) _ _
  have hs : ‖amp S i - amp S (bar i)‖^2 =
      ‖amp S i‖^2 - 2 * defect S i + ‖amp S (bar i)‖^2 :=
    norm_sub_sq (𝕜 := ℂ) _ _
  rw [amp_sum,S.norm_ψ] at ha
  rw [energy,defect_bar]
  linarith only [ha,hs,sq_nonneg ‖amp S i - amp S (bar i)‖]

/-- The weighted triangle inequality needed to keep a linear factor of path length. -/
theorem energy_step (i j k) {n : ℝ} (hn : 0 ≤ n) :
    n * energy S i k ≤ (n+1) * (energy S i j + n * energy S j k) := by
  have hl := pow_le_pow_left₀ (norm_nonneg _)
    (norm_sub_le_norm_sub_add_norm_sub (amp S i) (amp S j) (amp S k)) 2
  have h := mul_le_mul_of_nonneg_left hl hn
  unfold energy
  linarith only [h,sq_nonneg (‖amp S i - amp S j‖ - n * ‖amp S j - amp S k‖),
    defect_nonneg S i, mul_nonneg (sq_nonneg (n+1)) (defect_nonneg S j),
    mul_nonneg (sq_nonneg n) (defect_nonneg S k)]

variable [Fintype X] [Fintype Y] {G : Game X Y (Fin 2) (Fin 2)} {W : ℝ}

/-- Each implication incurs only the charge at its source. -/
theorem energy_edge (w : Budget G W) {i j} (e : Edge G i j) :
    energy S i j ≤ prob S j - prob S i + 2 * W * loss G S i := by
  rw [energy_eq,mul_assoc]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  cases e with
  | @left x y a b h =>
    simp only [bar,other_other]
    change (⟪S.alice x a S.ψ,S.bob y b S.ψ⟫_ℂ).re ≤ _
    rw [(S.alice_pos x a).inner_left_eq_inner_right]
    exact h.le_incident w S.corr_isProb
  | @right x y a b h =>
    simp only [bar,other_other]
    change (⟪S.bob y b S.ψ,S.alice x a S.ψ⟫_ℂ).re ≤ _
    rw [(S.bob_pos y b).inner_left_eq_inner_right]
    exact h.swap.le_incident w.swap (exchange S).corr_isProb

#print axioms energy_bar
#print axioms energy_step
#print axioms energy_edge

end
end MIPStar.Connes.Binary
