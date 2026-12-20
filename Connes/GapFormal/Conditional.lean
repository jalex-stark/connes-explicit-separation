import Connes.GapFormal.Average
import Connes.GapFormal.Entropy
import Connes.Dinur.BridgeJoin.Realize

/-! Dinur/paper/power.tex, lem:expose. All flag laws use the unconditioned product.
At a question of zero marginal probability a fixed point mass is used. -/
noncomputable section
namespace MIPStar.GapFormal
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin Finset
open scoped MatrixOrder Classical
set_option maxHeartbeats 800000

variable {X Y A B ι : Type} [Fintype X] [Fintype Y]

/-- Normalize a row or column, using an arbitrary point mass on null marginals (lem:expose). -/
def posterior [Nonempty X] (p : X → ℝ) (x : X) : ℝ :=
  if ∑ i, p i = 0 then if x = Classical.arbitrary X then 1 else 0 else p x / ∑ i, p i

/-- The posterior has unit mass even on a null conditioning event (lem:expose). -/
theorem posterior_total [Nonempty X] (p : X → ℝ) : ∑ x, posterior p x = 1 := by
  by_cases h : ∑ x, p x = 0
  · simp [posterior, h]
  · simp only [posterior, if_neg h, ← Finset.sum_div, div_self h]

/-- All posterior weights are nonnegative (lem:expose). -/
theorem posterior_pos [Nonempty X] {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (x : X) :
    0 ≤ posterior p x := by
  unfold posterior
  split
  · split <;> simp
  · exact div_nonneg (hp _) (sum_nonneg fun _ _ => hp _)

/-- Weighting a posterior average by its original mass recovers the unnormalized sum
(lem:expose). -/
lemma reaverage [Nonempty X] {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (f : X → ℝ) :
    (∑ x, p x * ∑ i, posterior p i * f i) = ∑ x, p x * f x := by
  rw [← Finset.sum_mul, Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_assoc]
  by_cases h : ∑ i, p i = 0
  · have hi := single_le_sum (f := p) (fun i _ => hp i) (mem_univ i)
    have hz : p i = 0 := le_antisymm (hi.trans h.le) (hp _)
    rw [h, zero_mul, hz]
  · rw [posterior, if_neg h, mul_div_cancel₀ _ h]

variable (G : Game X Y A B)

/-- Law of Alice's question conditional on Bob's (lem:expose). -/
def leftLaw [Nonempty X] (y : Y) := posterior (fun x => G.μ x y)

/-- Law of Bob's question conditional on Alice's (lem:expose). -/
def rightLaw [Nonempty Y] (x : X) := posterior (G.μ x)

variable [Fintype A] [Fintype B]

/-- The conditional weights of the left question are nonnegative (lem:expose). -/
lemma left_nn [Nonempty X] (y : Y) (x : X) : 0 ≤ leftLaw G y x :=
  posterior_pos (fun x => G.μ_nonneg x y) x

/-- The conditional weights of the right question are nonnegative (lem:expose). -/
lemma right_nn [Nonempty Y] (x : X) (y : Y) : 0 ≤ rightLaw G x y :=
  posterior_pos (G.μ_nonneg x) y

/-- Resampling the left question given the right preserves the joint law (lem:expose). -/
lemma reaverage_left [Nonempty X] (f : X → Y → ℝ) :
    avg G (fun _ y => ∑ i, leftLaw G y i * f i y) = avg G f := by
  unfold avg
  rw [sum_comm, sum_comm (f := fun x y => G.μ x y * f x y)]
  exact sum_congr rfl fun y _ => reaverage (fun x => G.μ_nonneg x y) (fun x => f x y)

/-- Resampling the right question given the left preserves the joint law (lem:expose). -/
lemma reaverage_right [Nonempty Y] (f : X → Y → ℝ) :
    avg G (fun x _ => ∑ i, rightLaw G x i * f x i) = avg G f :=
  sum_congr rfl fun x _ => reaverage (G.μ_nonneg x) (f x)

#print axioms reaverage_left
#print axioms reaverage_right
end MIPStar.GapFormal
