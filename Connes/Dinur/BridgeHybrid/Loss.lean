import Connes.Dinur.BridgeHybrid.Opposite

/-! Restriction to losing readouts is a contraction of the stacked array. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgeHybrid
open MIPStar.Connes.Dinur.Bridge MIPStar.Connes.Dinur.BridgeJoin
open MIPStar.Connes.Dinur.BridgePath
open Matrix Finset
open scoped MatrixOrder Kronecker ComplexOrder

variable {A B D ι κ : Type} [Fintype A] [Fintype B] [Fintype D]

def keep (test : A → B → Bool) (w : A × B × D → ℂ) : A × B × D → ℂ :=
  stack fun a => stack fun b => if test a b then (fun d => w (a,b,d)) else 0

theorem keep_sq (test : A → B → Bool) (w : A × B × D → ℂ) :
    BridgeJoin.sq (keep test w) =
      ∑ a, ∑ b, if test a b then BridgeJoin.sq (fun d => w (a,b,d)) else 0 := by
  simp only [keep, sq_stack]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  split
  · rfl
  · simp [BridgeJoin.sq]

theorem keep_sq_le (test : A → B → Bool) (w : A × B × D → ℂ) :
    BridgeJoin.sq (keep test w) ≤ BridgeJoin.sq w := by
  rw [keep_sq, sq_slice w]
  refine sum_le_sum fun a _ => ?_
  rw [sq_slice]
  refine sum_le_sum fun b _ => ?_
  split
  · exact le_rfl
  · exact sq_nonnegative _

theorem keep_chord (test : A → B → Bool) (v w : A × B × D → ℂ) :
    chord (keep test v) (keep test w) ≤ chord v w := by
  have h : keep test v - keep test w = keep test (v - w) := by
    funext p
    obtain ⟨a,b,d⟩ := p
    cases he : test a b <;> simp [keep, stack, he]
  rw [chord, h, chord]
  exact Real.sqrt_le_sqrt (keep_sq_le test _)

theorem root_change (test : A → B → Bool) (v w : A × B × D → ℂ) :
    Real.sqrt (BridgeJoin.sq (keep test v)) ≤
      Real.sqrt (BridgeJoin.sq (keep test w)) + chord v w := by
  have h := chord_triangle (keep test v) (keep test w) 0
  have zero (z : A × B × D → ℂ) : chord z 0 = Real.sqrt (BridgeJoin.sq z) := by
    rw [chord, sub_zero]
  rw [zero, zero, add_comm] at h
  exact h.trans (add_le_add le_rfl (keep_chord test v w))

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem event_both (v : ι × κ → ℂ) (P : Projectors A ι) (Q : Projectors B κ)
    (test : A → B → Bool) :
    BridgeJoin.sq (keep test (bothArray v P Q)) = event v P Q test := by
  rw [keep_sq, event]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  split
  · change BridgeJoin.sq ((P.E a ⊗ₖ Q.E b) *ᵥ v) = _
    rw [sq_factor, gram, gram, proj_star, proj_star, P.proj, Q.proj]
  · rfl

theorem event_change (v w : ι × κ → ℂ)
    (P P' : Projectors A ι) (Q Q' : Projectors B κ) (test : A → B → Bool) :
    Real.sqrt (event v P Q test) ≤ Real.sqrt (event w P' Q' test) +
      chord (bothArray v P Q) (bothArray w P' Q') := by
  rw [← event_both, ← event_both]
  exact root_change _ _ _

theorem change_left (v : ι × κ → ℂ) (P P' : Projectors A ι) (Q : Projectors B κ)
    (test : A → B → Bool) :
    Real.sqrt (event v P Q test) ≤ Real.sqrt (event v P' Q test) +
      chord (leftArray v P) (leftArray v P') := by
  have h := event_change v v P P' Q Q test
  rw [← appendR_left, ← appendR_left, chord_appendR] at h
  exact h

theorem change_right (v : ι × κ → ℂ) (P : Projectors A ι) (Q Q' : Projectors B κ)
    (test : A → B → Bool) :
    Real.sqrt (event v P Q test) ≤ Real.sqrt (event v P Q' test) +
      chord (rightArray v Q) (rightArray v Q') := by
  have h := event_change v v P P Q Q' test
  rw [← appendL_right, ← appendL_right, chord_appendL] at h
  exact h

#print axioms keep_chord
#print axioms event_both
#print axioms change_left
#print axioms change_right

end MIPStar.Connes.Dinur.BridgeHybrid
