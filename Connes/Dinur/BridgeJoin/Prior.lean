import Connes.Dinur.BridgeJoin.Predicate
import Connes.Dinur.BridgeFiber.Uniform

noncomputable section
namespace MIPStar.Connes.Dinur.BridgeJoin
open scoped MatrixOrder Kronecker ComplexOrder
open Matrix Finset
open MIPStar.Connes.Dinur.Bridge
set_option maxHeartbeats 1000000

/-! The old law gives a uniform pair of indices and an arbitrary
correlation. In the inspected law, the flags carry two extra uniform
representatives. The support identities remove them before applying a
fixed-play bound. -/

open BridgeFiber

abbrev Flags (Ω I J : Type) := Ω × I × J

def uniform (X : Type) [Fintype X] [Nonempty X] : Law X :=
  ⟨fair X, fair_nonneg, fair_total _⟩

variable {Ω I J O P : Type} [Fintype Ω] [Fintype I] [Fintype J] [Fintype O] [Fintype P]

def expect (h z : I → J → O → P → ℝ) :=
  ∑ i, fair I i * ∑ j, fair J j * ∑ o, ∑ p, h i j o p * z i j o p

def prob (h : I → J → O → P → ℝ) : Prop :=
  (∀ i j o p, 0 ≤ h i j o p) ∧ ∀ i j, ∑ o, ∑ p, h i j o p = 1

theorem expect_mono {h z z' : I → J → O → P → ℝ} (hh : prob h)
    (hz : ∀ i j o p, z i j o p ≤ z' i j o p) : expect h z ≤ expect h z' := by
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (fair_nonneg i)
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (fair_nonneg j)
  exact sum_le_sum fun o _ => sum_le_sum fun p _ =>
    mul_le_mul_of_nonneg_left (hz _ _ _ _) (hh.1 _ _ _ _)

theorem expect_price [Nonempty I] [Nonempty J]
    {h z w : I → J → O → P → ℝ} (hh : prob h) {d : ℝ}
    (hz : ∀ i j o p, z i j o p ≤ d * (1 - w i j o p)) :
    expect h z ≤ d * (1 - expect h w) := by
  refine (expect_mono hh hz).trans_eq ?_
  unfold expect
  simp_rw [mul_left_comm (h _ _ _ _) d, ← Finset.mul_sum, mul_left_comm (fair J _) d,
    ← Finset.mul_sum, mul_left_comm (fair I _) d, ← Finset.mul_sum]
  simp only [mul_sub, mul_one, sum_sub_distrib, hh.2, fair_total]

theorem expect_average (h : I → J → O → P → ℝ)
    (z : Ω → I → J → O → P → ℝ) :
    (∑ i, fair I i * ∑ j, fair J j * ∑ ω, fair Ω ω *
       ∑ o, ∑ p, h i j o p * z ω i j o p) =
    expect h (fun i j o p => ∑ ω, fair Ω ω * z ω i j o p) := by
  refine sum_congr rfl fun i _ => congrArg (fair I i * ·) ?_
  refine sum_congr rfl fun j _ => congrArg (fair J j * ·) ?_
  simp only [Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun o _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun p _ => sum_congr rfl fun ω _ => mul_left_comm _ _ _

variable {K X Y A B L R : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
  [Fintype L] [Fintype R] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Nonempty Ω] [Nonempty I] [Nonempty J]
variable (H : Scheme (Flags Ω I J) L X I) (G : Scheme (Flags Ω I J) R Y J)
  (r : Readout (Flags Ω I J) K L R X A I O) (s : Readout (Flags Ω I J) K R L Y B J P)
  (α : Flags Ω I J → X → I → L → ℝ) (β : Flags Ω I J → Y → J → R → ℝ)
  (h : I → J → O → P → ℝ)

/-- This is a disintegration identity only for functions that cannot
distinguish two representatives of their actual fibers. -/
def Prior : Prop :=
  ∀ z : Flags Ω I J → I → J → ℝ,
    (∀ f i j, H.base f i ≠ 0 → G.base f j ≠ 0 → z f i j = z (f.1,i,j) i j) →
    (∑ f, fair _ f * ∑ i, H.base f i * ∑ j, G.base f j * z f i j) =
      ∑ i, fair I i * ∑ j, fair J j * ∑ ω, fair Ω ω * z (ω,i,j) i j

def chance (i : I) (j : J) (o : O) (p : P) :=
  ∑ ω, fair Ω ω * (if r.tag (ω,i,j) i o = s.tag (ω,i,j) j p then (1 : ℝ) else 0)

def joint (x : X) (y : Y) (test : A → B → Bool) (i : I) (j : J) (o : O) (p : P) :=
  ∑ ω, fair Ω ω * (if r.tag (ω,i,j) i o = s.tag (ω,i,j) j p then
    kernel r s α β x y test (ω,i,j) i j o p else 0)

/-- At supported indices, the tag equality, and the fresh test kernel
can only observe the exposed data. -/
structure Stable : Prop where
  same : ∀ f i j, H.base f i ≠ 0 → G.base f j ≠ 0 → ∀ o p,
    (r.tag f i o = s.tag f j p ↔ r.tag (f.1,i,j) i o = s.tag (f.1,i,j) j p)
  see : ∀ f i j, H.base f i ≠ 0 → G.base f j ≠ 0 → ∀ x y test o p,
    kernel r s α β x y test f i j o p = kernel r s α β x y test (f.1,i,j) i j o p

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem play_match (prior : Prior H G) (stable : Stable H G r s α β) :
    matched (uniform _) H G r s h = expect h (chance r s) := by
  unfold matched
  apply Eq.trans (prior _ ?_)
  · convert expect_average h (fun ω i j o p =>
      if r.tag (ω,i,j) i o = s.tag (ω,i,j) j p then (1 : ℝ) else 0) using 1
    simp only [mul_ite, mul_one, mul_zero]
  · intro f i j hi hj
    simp only [stable.same f i j hi hj]

theorem play_joint (prior : Prior H G) (stable : Stable H G r s α β)
    (x : X) (y : Y) (test : A → B → Bool) :
    mass (fresh (uniform _) H G r s α β h x y) test =
      expect h (joint r s α β x y test) := by
  rw [fresh_test]
  apply Eq.trans (prior _ ?_)
  · exact expect_average h (fun ω i j o p =>
      if r.tag (ω,i,j) i o = s.tag (ω,i,j) j p then
        kernel r s α β x y test (ω,i,j) i j o p else 0)
  · intro f i j hi hj
    simp only [stable.same f i j hi hj, stable.see f i j hi hj]

#print axioms play_match
#print axioms play_joint
#print axioms expect_price
end MIPStar.Connes.Dinur.BridgeJoin
