import Connes.GapFormal.RollTotals

/-! costtranscript.tex eq:transcript. Fixed-state square coefficients rounded upward. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First.Stage
open Signal (Draw)
open Wire Finset SumTest
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F G L : Type} [Field F] [Fintype F]
local notation "Pts" => (Draw.uniform (Wide.V F))
local notation "Par" => (Draw.uniform F)
local notation "Keys" => (Draw.uniform (Report F))


open Real
namespace Rules

/-- Bound the total squared transfer coefficient over 153 stages by 192 (eq:transcript). -/
lemma fee_bound : fee^2*153 ≤ 192 := by
  have h : √slope ≤ 119/1000 := sqrt_le_iff.mpr ⟨by norm_num,by norm_num [slope]⟩
  have v := pow_le_pow_left₀ fee_nn (show fee ≤ 1119/1000 by unfold fee; linarith) 2
  linarith only [v]

/-- Solve the scalar correction inequality with the rounded comparison price (eq:transcript). -/
lemma roll_up {x y u i : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u)
    (hi : 991/1000*i ≤ u+x)
    (h : √x ≤ √(192*y)+√((218/1000)^2*(u+x))) :
    i ≤ 5/3*(u+192*y) := by
  have k := pairTriangle hu (show 0 ≤ 192*y by positivity) (le_refl (0:ℝ))
    (show 0 ≤ (218/1000)^2*(u+x) by positivity)
    (show √u ≤ √u+√(0:ℝ) by simp) h
  rw [zero_add,sqrt_mul (sq_nonneg _),sqrt_sq (by norm_num : (0:ℝ) ≤ 218/1000)] at k
  have b : 782/1000*√(u+x) ≤ √(u+192*y) := by linarith only [k]
  have e := pow_le_pow_left₀ (by positivity) b 2
  rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)] at e
  linarith only [e,hi,hu,hy]

/-- Sum the root estimates using the uniform average over stages (eq:transcript). -/
theorem sum_stages (e d c : Step → ℝ)
    (hd : ∀ j, 0 ≤ d j) (hc : ∀ j, 0 ≤ c j) (h : ∀ j, √(e j) ≤ √(d j)+fee*√(c j)) :
    √(∑ j, e j) ≤ √(192*(Draw.uniform Step).E c)+√(∑ j, d j) := by
  have l := Signal.sum_triangle (h:=e) hd (g:=fun j => fee^2*c j)
    (fun j => mul_nonneg (sq_nonneg _) (hc j)) fun j => by
      rw [sqrt_mul (sq_nonneg _),sqrt_sq fee_nn]
      exact (sqrt_le_iff.mp (h j)).2
  rw [← Finset.mul_sum,add_comm] at l
  refine l.trans (add_le_add_left (sqrt_le_sqrt ?_) _)
  simp only [Draw.E,Draw.uniform,Fintype.card_fin,Nat.cast_ofNat,← Finset.mul_sum,
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [fee_bound]) (sum_nonneg fun _ _ => hc _)

#print axioms roll_up
#print axioms sum_stages
end Rules
end MIPStar.GapFormal.ScalePrice.First.Stage
