import Connes.GapFormal.MenuMass

/-! Dinur/paper/costrest.tex eq:inspect. The posterior of an active
trial is defined on visible pairs, with zero on null pairs. The square
of its conditional skip probability is paid by the published variance. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Finset Connes.Dinur
set_option maxHeartbeats 1000000

variable {X D : Type} [Fintype X]
namespace Menu
variable (m : Menu X)

/-- The active component is bounded above by the physical pair weight (eq:inspect). -/
lemma act_le (z) : m.act z ≤ m.raw 1 z := by
  rw [raw,one_mul]
  exact le_add_of_nonneg_right (m.idle_nn _)

/-- Posterior probability of an active comparison at the observed pair (eq:inspect). -/
def active : Active X X where
  prob x y := m.act (x,y) / m.raw 1 (x,y)
  bounds _ _ := ⟨div_nonneg (m.act_nn _) (m.raw_nn zero_le_one _),
    div_le_one_of_le₀ (m.act_le _) (m.raw_nn zero_le_one _)⟩

/-- Multiplying the posterior by the visible weight recovers the active weight (eq:inspect). -/
lemma activated (z : X × X) : m.raw 1 z * m.active.prob z.1 z.2 = m.act z := by
  by_cases h : m.raw 1 z = 0
  · rw [h,zero_mul]
    exact le_antisymm (m.act_nn z) ((m.act_le z).trans_eq h)
  exact mul_div_cancel₀ _ h

/-- Conditional probability that a visible pair escapes inspection (eq:inspect). -/
def probSkip (q : ℝ) (z : X × X) := Coin.skip q (m.active.prob z.1 z.2)

/-- Applying the conditional skip probability gives exactly the discounted pair weight
(eq:inspect). -/
lemma after_skip (q : ℝ) (z : X × X) : m.raw 1 z * m.probSkip q z = m.raw q z := by
  rw [probSkip,Coin.skip,mul_add,mul_sub,mul_one,mul_left_comm _ q,m.activated]
  unfold raw
  ring

/-- On the physical game use the posterior average. It has the same first moment and at most the
second moment before forgetting the role (eq:inspect). -/
lemma skip_square (q : ℝ) (z : X × X) :
    m.raw 1 z * (m.probSkip q z)^2 ≤ m.raw (q^2) z := by
  let t := m.active.prob z.1 z.2
  have he : (Coin.skip q t)^2 ≤ Coin.skip (q^2) t := by
    have b := m.active.bounds z.1 z.2
    have h : 0 ≤ t*(1-t)*(1-q)^2 :=
      mul_nonneg (mul_nonneg b.1 (sub_nonneg.mpr b.2)) (sq_nonneg _)
    unfold Coin.skip
    linarith only [h]
  exact (mul_le_mul_of_nonneg_left he (m.raw_nn zero_le_one z)).trans_eq (m.after_skip _ z)

variable (V : X → X → D → D → Bool)

/-- The actual verifier uses the undiminished active roles (eq:inspect). -/
abbrev physical := m.game V 1 zero_le_one

/-- Identify the fresh game with the law of an uninspected coordinate (eq:inspect). -/
theorem skipLaw {q : ℝ} (hq : 0 ≤ q) :
    SkipLaw (m.physical V) (m.game V q hq) m.active q (W.U q) := by
  refine ⟨(m.total V q hq).trans_ne (W.U_pos hq).ne',?_⟩
  intro x y
  rw [physical,m.pair,m.pair,W.total,div_one]
  exact congrArg (· / W.U q) (m.after_skip q (x,y)).symm

/-- The tilt in the actual original distribution, including the skip coin (eq:inspect). -/
def tilt (s : X → Style) (q : ℝ) (x y : X) := m.probSkip q (x,y) * W.mid q (s x) (s y)

/-- Transfer the visible tilt average to the raw discounted integral (eq:inspect). -/
theorem average_tilt (s : X → Style) (q : ℝ) (f : X → X → ℝ) :
    avg (m.physical V) (fun x y => m.tilt s q x y*f x y) =
      m.integrate q (fun z => W.mid q (s z.1) (s z.2) * f z.1 z.2) := by
  rw [physical,avg_game,W.total,div_one]
  refine sum_congr rfl fun z _ => ?_
  simp only [tilt,← mul_assoc,m.after_skip]

/-- Bound the visible second moment using the undisclosed role (eq:inspect). -/
theorem average_sq (s : X → Style) (q : ℝ) :
    avg (m.physical V) (fun x y => (m.tilt s q x y)^2) ≤
      m.integrate (q^2) (fun z => (W.mid q (s z.1) (s z.2))^2) := by
  rw [physical,avg_game,W.total,div_one]
  refine sum_le_sum fun z _ => ?_
  dsimp only
  rw [tilt,mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (m.skip_square q z) (sq_nonneg _)

#print axioms skipLaw
#print axioms average_tilt
#print axioms average_sq
end Menu
end MIPStar.GapFormal.ScalePrice
