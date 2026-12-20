import Connes.Dinur.BridgeJoin.Mass
import Mathlib.Tactic.Linarith

noncomputable section
namespace MIPStar.Connes.Dinur.BridgeJoin
open scoped MatrixOrder Kronecker ComplexOrder
open Matrix Finset
open MIPStar.Connes.Dinur.Bridge
set_option maxHeartbeats 1000000

/-! Unnormalised event probabilities are squared norms. A single
reference strategy carries every event in every cell. -/

variable {X Y A B U V : Type} [Fintype A] [Fintype B]
  [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  {p : ℝ} {α : X → ℝ} {β : Y → ℝ} {m : X → Y → A → B → ℝ}
  (T : Transfer U V p α β m)

def mass (h : A → B → ℝ) (test : A → B → Bool) :=
  ∑ a, ∑ b, if test a b then h a b else 0

omit [DecidableEq U] in
theorem sq_comm (u v : U → ℂ) : sq (u-v) = sq (v-u) := by
  simp only [sq_norm, WithLp.toLp_sub, norm_sub_rev]

theorem root_bound {a b p : ℝ} (hp : p ≤ 1) (h : a ≤ b * (1-p)) :
    Real.sqrt a ≤ Real.sqrt b * Real.sqrt (1-p) := by
  rw [← Real.sqrt_mul' b (sub_nonneg.mpr hp)]
  exact Real.sqrt_le_sqrt h

def cost (a b d : ℝ) := Real.sqrt a + Real.sqrt b + Real.sqrt d

namespace Transfer

theorem position (x : X) (y : Y) (test : A → B → Bool) :
    event (T.z x y) (T.P x) (T.Q y) test = mass (m x y) test := by
  simp only [event, T.law, mass]

theorem to_ref (hp : p ≤ 1) (x : X) (y : Y) (test : A → B → Bool) :
    Real.sqrt (event T.ξ (T.P x) (T.Q y) test) ≤
      Real.sqrt (event (T.ρ x) (T.P x) (T.Q y) test) + Real.sqrt (α x) * Real.sqrt (1-p) := by
  refine (event_shift T.ξ (T.ρ x) _ _ test).trans (add_le_add le_rfl ?_)
  rw [sq_comm]
  exact root_bound hp (T.first x)

theorem to_mid (hp : p ≤ 1) (x : X) (y : Y) (test : A → B → Bool) :
    Real.sqrt (event (T.ρ x) (T.P x) (T.Q y) test) ≤
      Real.sqrt (mass (m x y) test) + Real.sqrt (β y) * Real.sqrt (1-p) := by
  refine (event_shift (T.ρ x) (T.z x y) _ _ test).trans ?_
  rw [T.position, sq_comm]
  exact add_le_add le_rfl (root_bound hp (T.second x y))

theorem additional (hp : p ≤ 1) (x : X) (y : Y) (test : A → B → Bool) :
    Real.sqrt (mass (m x y) test) ≤ Real.sqrt (event T.ξ (T.P x) (T.Q y) test) +
      (Real.sqrt (α x) + Real.sqrt (β y)) * Real.sqrt (1-p) := by
  rw [← T.position]
  have a := event_shift (T.z x y) (T.ρ x) (T.P x) (T.Q y) test
  have b := event_shift (T.ρ x) T.ξ (T.P x) (T.Q y) test
  rw [add_mul]
  linarith only [a,b, root_bound hp (T.first x), root_bound hp (T.second x y)]

theorem fail_mid (hp : p ≤ 1) (x : X) (y : Y) (bad : A → B → Bool) {d : ℝ}
    (h : mass (m x y) bad ≤ d * (1-p)) :
    Real.sqrt (event (T.ρ x) (T.P x) (T.Q y) bad) ≤
      (Real.sqrt (β y) + Real.sqrt d) * Real.sqrt (1-p) := by
  rw [add_mul,add_comm]
  exact (T.to_mid hp x y bad).trans (add_le_add (root_bound hp h) le_rfl)

theorem fail_ref (hp : p ≤ 1) (x : X) (y : Y) (bad : A → B → Bool) {d : ℝ}
    (h : mass (m x y) bad ≤ d * (1-p)) :
    Real.sqrt (event T.ξ (T.P x) (T.Q y) bad) ≤
      cost (α x) (β y) d * Real.sqrt (1-p) := by
  have h₁ := T.to_ref hp x y bad
  have h₂ := T.fail_mid hp x y bad h
  unfold cost
  linarith only [h₁,h₂]

theorem fail_sq (hp : p ≤ 1) (x : X) (y : Y) (bad : A → B → Bool) {d : ℝ}
    (h : mass (m x y) bad ≤ d * (1-p)) :
    event T.ξ (T.P x) (T.Q y) bad ≤ (cost (α x) (β y) d)^2 * (1-p) := by
  have hr := pow_le_pow_left₀ (Real.sqrt_nonneg _) (T.fail_ref hp x y bad h) 2
  rwa [Real.sq_sqrt (event_nn _ _ _ _), mul_pow, Real.sq_sqrt (sub_nonneg.mpr hp)] at hr

#print axioms additional
#print axioms fail_mid
#print axioms fail_sq
end Transfer
end MIPStar.Connes.Dinur.BridgeJoin
