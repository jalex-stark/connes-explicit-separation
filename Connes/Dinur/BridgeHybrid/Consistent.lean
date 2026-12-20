import Connes.Dinur.BridgeHybrid.Loss

/-!
The five-cell consistency estimate. The old test may be any Boolean function
of two coarsened readouts. The actual comparison events can contain additional
failure conditions. Every bound below applies to an arbitrary vector.
-/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgeHybrid
open MIPStar.Connes.Dinur.Bridge MIPStar.Connes.Dinur.BridgeJoin
open MIPStar.Connes.Dinur.BridgePath

/-- S and T are readout spaces, for instance old question × old answer.
The two copy maps live on the opposite sides. -/
structure Hybrid (A B S T : Type) where
  l1 : A → S
  l4 : A → S
  copy1 : B → S
  r2 : B → T
  r4 : B → T
  copy2 : A → T
  oldBad : S → T → Bool

variable {A B S T ι κ : Type}

namespace Hybrid
variable (D : Hybrid A B S T)

def loss12 (a : A) (b : B) := D.oldBad (D.l1 a) (D.r2 b)
def loss44 (a : A) (b : B) := D.oldBad (D.l4 a) (D.r4 b)

/-- Only pointwise implications between the specified failure tests are needed. -/
structure Checks (c11 c22 c41 c24 c44 : A → B → Bool) : Prop where
  h41 : ∀ a b, D.l4 a ≠ D.copy1 b → c41 a b = true
  h11 : ∀ a b, D.l1 a ≠ D.copy1 b → c11 a b = true
  h24 : ∀ a b, D.copy2 a ≠ D.r4 b → c24 a b = true
  h22 : ∀ a b, D.copy2 a ≠ D.r2 b → c22 a b = true
  h44 : ∀ a b, D.loss44 a b = true → c44 a b = true

theorem checks_of_pass {c11 c22 c41 c24 c44 : A → B → Bool}
    (h41 : ∀ a b, c41 a b = false → D.l4 a = D.copy1 b)
    (h11 : ∀ a b, c11 a b = false → D.l1 a = D.copy1 b)
    (h24 : ∀ a b, c24 a b = false → D.copy2 a = D.r4 b)
    (h22 : ∀ a b, c22 a b = false → D.copy2 a = D.r2 b)
    (h44 : ∀ a b, c44 a b = false → D.loss44 a b = false) :
    D.Checks c11 c22 c41 c24 c44 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b h
    cases he : c41 a b
    · exact (h (h41 a b he)).elim
    · rfl
  · intro a b h
    cases he : c11 a b
    · exact (h (h11 a b he)).elim
    · rfl
  · intro a b h
    cases he : c24 a b
    · exact (h (h24 a b he)).elim
    · rfl
  · intro a b h
    cases he : c22 a b
    · exact (h (h22 a b he)).elim
    · rfl
  · intro a b h
    cases he : c44 a b
    · rw [h44 a b he] at h
      contradiction
    · rfl

end Hybrid

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype S] [Fintype T]

/-- Move the left readout through a right copy, and the right readout
through a left copy. The intermediate arrays require no old test. -/
theorem both_changes (v : ι × κ → ℂ)
    (P1 : Projectors S ι) (P2 : Projectors T ι) (P4 : Projectors S ι)
    (Q1 : Projectors S κ) (Q2 Q4 : Projectors T κ) (test : S → T → Bool) :
    Real.sqrt (event v P1 Q2 test) ≤ Real.sqrt (event v P4 Q4 test) +
      (chord (leftArray v P4) (rightArray v Q1) +
       chord (leftArray v P1) (rightArray v Q1) +
       chord (leftArray v P2) (rightArray v Q4) +
       chord (leftArray v P2) (rightArray v Q2)) := by
  have hl := chord_triangle (leftArray v P1) (rightArray v Q1) (leftArray v P4)
  have hr := chord_triangle (rightArray v Q2) (leftArray v P2) (rightArray v Q4)
  rw [chord_symm (rightArray v Q1) (leftArray v P4)] at hl
  rw [chord_symm (rightArray v Q2) (leftArray v P2)] at hr
  linarith only [hl, hr, change_left v P1 P4 Q2 test, change_right v P4 Q2 Q4 test]

variable [Fintype A] [Fintype B] [DecidableEq S] [DecidableEq T]
  {c11 c22 c41 c24 c44 : A → B → Bool}

/-- The paper's consistency inequality on a general finite vector. -/
theorem consistent (v : ι × κ → ℂ) (P1 P2 P4 : Projectors A ι) (Q1 Q2 Q4 : Projectors B κ)
    (D : Hybrid A B S T) (h : D.Checks c11 c22 c41 c24 c44) :
    Real.sqrt (event v P1 Q2 D.loss12) ≤ Real.sqrt (event v P4 Q4 c44) + Real.sqrt 2 *
      (Real.sqrt (event v P4 Q1 c41) + Real.sqrt (event v P1 Q1 c11) +
       Real.sqrt (event v P2 Q4 c24) + Real.sqrt (event v P2 Q2 c22)) := by
  have h0 := both_changes v (group P1 D.l1) (group P2 D.copy2) (group P4 D.l4)
    (group Q1 D.copy1) (group Q2 D.r2) (group Q4 D.r4) D.oldBad
  rw [event_group, event_group] at h0
  have a := copy_le v P4 Q1 D.l4 D.copy1 c41 h.h41
  have b := copy_le v P1 Q1 D.l1 D.copy1 c11 h.h11
  have c := copy_le v P2 Q4 D.copy2 D.r4 c24 h.h24
  have d := copy_le v P2 Q2 D.copy2 D.r2 c22 h.h22
  have e := Real.sqrt_le_sqrt (event_mono v P4 Q4 h.h44)
  refine h0.trans ?_
  rw [mul_add, mul_add, mul_add]
  exact add_le_add e (add_le_add (add_le_add (add_le_add a b) c) d)

/-- If all five ordinary cells have the same cap, their combined price is
the factor 1 + 4 √2 in the closed trial. -/
theorem consistent_cap (v : ι × κ → ℂ)
    (P1 P2 P4 : Projectors A ι) (Q1 Q2 Q4 : Projectors B κ)
    (D : Hybrid A B S T) (h : D.Checks c11 c22 c41 c24 c44) {e : ℝ}
    (h44 : Real.sqrt (event v P4 Q4 c44) ≤ e)
    (h41 : Real.sqrt (event v P4 Q1 c41) ≤ e)
    (h11 : Real.sqrt (event v P1 Q1 c11) ≤ e)
    (h24 : Real.sqrt (event v P2 Q4 c24) ≤ e)
    (h22 : Real.sqrt (event v P2 Q2 c22) ≤ e) :
    Real.sqrt (event v P1 Q2 D.loss12) ≤ (1 + 4 * Real.sqrt 2) * e := by
  refine (consistent v P1 P2 P4 Q1 Q2 Q4 D h).trans ?_
  have hs := add_le_add (add_le_add (add_le_add h41 h11) h24) h22
  refine (add_le_add h44 (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _))).trans_eq ?_
  ring

#print axioms Hybrid.checks_of_pass
#print axioms both_changes
#print axioms consistent
#print axioms consistent_cap

end MIPStar.Connes.Dinur.BridgeHybrid
