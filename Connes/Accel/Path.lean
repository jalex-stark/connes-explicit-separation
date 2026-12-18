module

public import Connes.Accel.Scalar
public import Connes.Accel.Pairing

@[expose] public section
/-! Distance and pairing bounds along a single heat path. Pairings
are summed against a fixed test, so no weak-gap assumption on that
test or on its heat trajectory is needed. -/
namespace MIPStar.Connes.Accel
open ThomGame.Analysis Crown

variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d} {X : CMatrix d} {q : ℝ}

def Gap (U : Fin h → UnitaryMatrix d) (q : ℝ) (X : CMatrix d) : Prop :=
  cost U X / 200 ≤ hsNorm (X - matrixLazyMarkov U X)^2 + q^2

def Path (U : Fin h → UnitaryMatrix d) (n : ℕ) (q : ℝ) (X : CMatrix d) : Prop :=
  ∀ i < n, Gap U q (heat U i X)

structure Estimate (U : Fin h → UnitaryMatrix d) (n : ℕ) (q : ℝ) (X : CMatrix d) : Prop where
  dist : hsNorm (X - heat U n X) ≤ 30 * Real.sqrt (cost U X) + n*q
  root : Real.sqrt (cost U (heat U n X)) ≤ 16*q
  pairing : ∀ Z, (metric d).dot (X - heat U n X) Z ≤
    (450*Real.sqrt (cost U X) + 30*n*q) * Real.sqrt (cost U Z)

variable [NeZero d] [NeZero h]

theorem Path.sums (h : Path U n q X) (hq : 0 ≤ q) :
    cost U (heat U n X) ≤ (1 - 1/200:ℝ)^n * cost U X + 200*q^2 ∧
    hsNorm (X - heat U n X) ≤
      30 * (Real.sqrt (cost U X) - Real.sqrt (cost U (heat U n X))) + n*q ∧
    ∀ Z, (metric d).dot (X - heat U n X) Z ≤
      (450*(Real.sqrt (cost U X) - Real.sqrt (cost U (heat U n X))) +
       30*n*q) * Real.sqrt (cost U Z) := by
  induction n with
  | zero =>
    simp only [heat,pow_zero,Module.End.one_apply, one_mul,Nat.cast_zero,mul_zero,
      zero_mul,add_zero,sub_self,hsNorm_zero,le_refl,true_and]
    refine ⟨le_add_of_nonneg_right (by positivity),fun Z => ?_⟩
    rw [← sub_self X,(metric d).sub,sub_self]
  | succ n ih =>
    let Y := heat U n X
    let T := matrixLazyMarkov U Y
    obtain ⟨a,b,c⟩ := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have gap : cost U Y / 200 ≤ hsNorm (Y-T)^2 + q^2 := h n (Nat.lt_succ_self n)
    have drop : cost U T ≤ cost U Y - hsNorm (Y-T)^2 := by
      rw [cost_egy,cost_egy]
      exact finiteUCP_matrix_energy_drop U Y
    obtain ⟨l,r⟩ := scalar (cost_pos _ _) (hsNorm_nonneg _) hq drop gap
    have eq : heat U (n+1) X = T := by rw [heat,pow_succ',Module.End.mul_apply]
    rw [eq, Nat.cast_succ]
    change cost U Y ≤ _ at a
    change hsNorm (X-Y) ≤ 30 * (Real.sqrt (cost U X) - Real.sqrt (cost U Y)) + _ at b
    refine ⟨?_,?_,?_⟩
    · rw [pow_succ]
      linarith only [a,drop,gap]
    · linarith only [triangle X Y T,b,l]
    · intro Z
      have v := c Z
      change (metric d).dot (X-Y) Z ≤
        (450*(Real.sqrt (cost U X) - Real.sqrt (cost U Y)) + 30*n*q) * _ at v
      have u : (metric d).dot (Y-T) Z ≤ _ :=
        (step_cs U Y Z).trans (mul_le_mul_of_nonneg_right r (Real.sqrt_nonneg _))
      rw [show X-T = X-Y+(Y-T) by abel, (metric d).add]
      linarith only [u,v]

theorem Path.estimate (h : Path U n q X) (hn : n = 2^21) (hq : 0 ≤ q)
    (hx : tiny 10840 * cost U X ≤ q^2) : Estimate U n q X := by
  obtain ⟨u,v,w⟩ := h.sums hq
  refine ⟨v.trans (by linarith only [Real.sqrt_nonneg (cost U (heat U n X))]),?_,?_⟩
  · apply Real.sqrt_le_iff.mpr
    have t := (mul_le_mul_of_nonneg_right (decay n hn) (cost_pos U X)).trans hx
    exact ⟨by positivity,by linarith only [u,t,sq_nonneg q]⟩
  · intro Z
    exact (w Z).trans (mul_le_mul_of_nonneg_right
      (by linarith only [Real.sqrt_nonneg (cost U (heat U n X))]) (Real.sqrt_nonneg _))

#print axioms Path.estimate
end MIPStar.Connes.Accel
