import Connes.GapFormal.Scale

/-! PRODUCT_CODE.md §4, correl.tex eq:update. Check the single-step witnesses in
groups and retain the actual endpoint of each group. -/
namespace MIPStar.GapFormal.ProductSchedule
open Connes.Dinur Connes.Dinur.Block
set_option maxHeartbeats 900000

/-- A prefix of the root list gives the advertised lower bound at its own end,
so the next prefix can start there (eq:update). -/
lemma prefix_bound {x t g i : ℕ} {vs : List ℕ} {X d : ℕ → ℝ}
    (h : Rate.Bounds 5 1 15000 X d) (time : i+t = 15000) (base : M ≤ x)
    (start : (x:ℝ) ≤ X i) (cert : Rate.check 5 1 g vs x t = true) :
    (g:ℝ) ≤ X (i+vs.length) := by
  induction vs generalizing i x t with
  | nil =>
    rw [Rate.check] at cert
    have e : g ≤ x := Nat.ble_eq.mp cert
    exact (show (g:ℝ) ≤ x by exact_mod_cast e).trans start
  | cons v vs ih =>
    cases t with
    | zero => simp [Rate.check] at cert
    | succ t =>
      simp only [Rate.check,Bool.and_eq_true,Nat.ble_eq] at cert
      have k := Rate.single h (by decide) base start time cert.1.1 cert.1.2
      rw [show i + (v::vs).length = i+1+vs.length by simp only [List.length_cons]; omega]
      exact ih (by omega) (base.trans (Nat.le_add_right _ _)) k cert.2

/-- At the two stated indices, the lower bounds propagate by the update in eq:update. -/
def Span (i x j y : ℕ) : Prop :=
  ∀ {X d : ℕ → ℝ}, Rate.Bounds 5 1 15000 X d → (x:ℝ) ≤ X i → (y:ℝ) ≤ X j

/-- Validate the roots and the length of one group in PRODUCT_CODE.md §4. -/
theorem segment {i x t j y : ℕ} (vs : List ℕ)
    (time : i+t = 15000) (base : M ≤ x) (len : i+vs.length = j)
    (cert : Rate.check 5 1 y vs x t = true) : Span i x j y := by
  subst j
  exact fun h k => prefix_bound h time base k cert

#print axioms prefix_bound
#print axioms segment
end MIPStar.GapFormal.ProductSchedule
