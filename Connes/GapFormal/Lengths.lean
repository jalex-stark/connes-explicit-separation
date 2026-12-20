import Connes.GapFormal.Tariff

/-! Dinur/paper/costterminal.tex. Evaluate the prefix stage contribution as
a uniform arithmetic progression, keeping the sum exact on each type. -/
noncomputable section
namespace MIPStar.GapFormal.Signal.Tariff
open Finset Connes.Dinur.Packing
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

/-- At the central stage the 19 offsets are -9 through 9 (sec:terminal). -/
private lemma offsets :
    (∑ j : Fin 19, ((j.val:ℝ) - 9)) = 0 ∧
    (∑ j : Fin 19, ((j.val:ℝ) - 9)^2) = 570 := by
  norm_num [Fin.sum_univ_succ]

/-- Sum the squares of a progression centered on the middle of 19 terms (sec:terminal). -/
private lemma progression (v s : ℝ) :
    (∑ j : Fin 19, (v + s*((j.val:ℝ)-9))) = 19*v ∧
    (∑ j : Fin 19, (v + s*((j.val:ℝ)-9))^2) = 19*v^2 + 570*s^2 := by
  have h (x : ℝ) : (v+s*x)^2 = v^2 + 2*v*s*x + s^2*x^2 := by ring
  simp only [h, sum_add_distrib, ← mul_sum, offsets.1, offsets.2, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  constructor <;> ring

variable (t : Tariff)

/-- Six individual probabilities and two prefix families evaluated on a function with a known sum
on each family (sec:terminal). -/
def evaluate (f : Kind → ℝ) (z : Bool → ℝ) : ℝ :=
  let g x := t.marginal (x,.inl 0)*f (x,.inl 0) +
    t.marginal (x,.inl 1)*f (x,.inl 1) + t.marginal (x,.inl 2)*f (x,.inl 2) +
    t.marginal (x,.inr 9)*z x
  g true + g false

/-- Evaluate the format average by grouping the prefix stages (sec:terminal). -/
lemma evaluate_eq (f : Kind → ℝ) (z : Bool → ℝ)
    (h : ∀ x, ∑ j, f (x,.inr j) = z x) :
    (∑ i, t.marginal i * f i) = t.evaluate f z := by
  have hz (x) : (∑ r : Role, t.marginal (x,r) * f (x,r)) =
      t.marginal (x,.inl 0)*f (x,.inl 0) + t.marginal (x,.inl 1)*f (x,.inl 1) +
      t.marginal (x,.inl 2)*f (x,.inl 2) + t.marginal (x,.inr 9)*z x := by
    rw [Fintype.sum_sum_type]
    congr 1
    · simp [Fin.sum_univ_succ,add_assoc]
    · change (∑ j, t.marginal (x,.inr 9) * f (x,.inr j)) = _
      rw [← mul_sum, h]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, hz, hz]
  rfl

/-- Reduce normalization to the constant observable on the grouped formats (sec:terminal). -/
lemma unit_mass :
    (∑ i, t.marginal i) = t.evaluate (fun _ => 1) (fun _ => 19) := by
  simpa only [mul_one] using t.evaluate_eq (fun _ => 1) (fun _ => 19) (by simp)

/-- Center and scaled variance for a profile with prefix increment s (sec:terminal). -/
def PriceCheck (w : Kind → ℕ) (s m v : ℝ) : Prop :=
  t.evaluate (fun i => w i - m) (fun x => 19*((w (x,.inr 9):ℝ)-m)) ≤ 0 ∧
  t.evaluate (fun i => (w i - m)^2)
    (fun x => 19*((w (x,.inr 9):ℝ)-m)^2 + 570*s^2) ≤ v

/-- Derive a width law from its moment and range checks (sec:terminal). -/
theorem check_law (w : Kind → ℕ) (s m v R : ℝ)
    (hp : ∀ i, 0 ≤ t.marginal i) (ht : ∑ i, t.marginal i = 1)
    (lin : ∀ x j, (w (x,.inr j):ℝ) = w (x,.inr 9) + s*((j.val:ℝ)-9))
    (hs : t.PriceCheck w s m v)
    (hr : ∀ i, |(w i:ℝ) - m| ≤ R) :
    Law t.marginal (fun i => w i) m v R := by
  have e (x j) : (w (x,.inr j):ℝ) - m = (w (x,.inr 9) - m) + s*((j.val:ℝ)-9) := by
    rw [lin x j]
    ring
  refine ⟨hp, ht, ?_, ?_,hr⟩
  · refine le_trans (t.evaluate_eq (fun i => w i - m)
      (fun x => 19*((w (x,.inr 9):ℝ)-m)) ?_).le hs.1
    intro x
    refine Eq.trans (sum_congr rfl fun j _ => ?_) (progression ((w (x,.inr 9):ℝ)-m) s).1
    exact e x j
  · refine le_trans (t.evaluate_eq (fun i => (w i - m)^2)
      (fun x => 19*((w (x,.inr 9):ℝ)-m)^2 + 570*s^2) ?_).le hs.2
    intro x
    refine Eq.trans (sum_congr rfl fun j _ => ?_) (progression ((w (x,.inr 9):ℝ)-m) s).2
    exact congrArg (fun v : ℝ => v^2) (e x j)

/-- Each successive prefix adds eighteen question bits (sec:terminal). -/
lemma linear_questions (x) (j : Fin 19) :
    (t.questions (x,.inr j):ℝ) = t.questions (x,.inr 9) + 18*((j.val:ℝ)-9) := by
  norm_num [questions]
  ring

/-- The prefix reply length is independent of its stage (sec:terminal). -/
lemma linear_answers (x) (j : Fin 19) :
    (t.answers (x,.inr j):ℝ) = t.answers (x,.inr 9) + 0*((j.val:ℝ)-9) := by
  simp [answers]

#print axioms evaluate_eq
#print axioms check_law
end MIPStar.GapFormal.Signal.Tariff
