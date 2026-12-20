import Connes.GapFormal.SlotWord

/-! costfirst.tex. First four coordinates suffice to recover both line parameters. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First.Slot
open Signal (Draw)
open Arc Stage Finset
open Wide (V Answer Lines through readAt Outcome)
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F A B Z : Type} [Field F] [Fintype F]
local notation "U" => Draw.uniform


/-- Select the first four coordinates for the rank test (sec:intermediate). -/
def four : Fin 4 ↪ Step := Fin.castLEEmb (by decide)
/-- Project a direction to the four tested coordinates (sec:intermediate). -/
def head (x : V F) : Fin 4 → F := fun i => x (four i)
/-- Require a nonzero projection of the direction (sec:intermediate). -/
def regular (x : V F) := head x ≠ 0
/-- Require the two projected directions to have rank two (sec:intermediate). -/
def independent (x y : V F) :=
  regular x ∧ ¬∃ c : F, head y = c • head x

omit [Fintype F]
/-- A regular direction determines the multiplier in a scalar multiple (sec:intermediate). -/
lemma regular_eq {x : V F} (h : regular x) {a b : F} (e : a • x = b • x) : a = b := by
  have n : x ≠ 0 := fun k => h (k ▸ rfl)
  exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul,e,sub_self] :
    (a-b) • x = 0)).resolve_right n)

/-- Independent directions have no nontrivial linear dependence (sec:intermediate). -/
lemma independent_eq {x y : V F} (h : independent x y) {a b : F} (e : a • x = b • y) :
    a = 0 ∧ b = 0 := by
  by_cases k : b = 0
  · exact ⟨regular_eq h.1 (e.trans (by rw [k,zero_smul,zero_smul])),k⟩
  have m : y = (b⁻¹*a) • x := by rw [mul_smul,e,inv_smul_smul₀ k]
  exact False.elim (h.2 ⟨_,by rw [m]; rfl⟩)

/-- Two visible origins with independent directions determine both parameters (sec:intermediate). -/
lemma origin {x y z t : V F} {a b c d : F}
    (h : independent x y) (e : z-a • x = t-b • x) (f : z-c • y = t-d • y) :
    a = b ∧ c = d := by
  have u : (a-b) • x = (c-d) • y := by
    rw [sub_smul,sub_smul,← sub_eq_sub_iff_sub_eq_sub.mp e,
      ← sub_eq_sub_iff_sub_eq_sub.mp f]
  exact (independent_eq h u).imp sub_eq_zero.mp sub_eq_zero.mp

/-- A visible point and regular direction determine the line parameter (sec:intermediate). -/
lemma current {x z : V F} {a b : F} (h : regular x) (e : z-a • x = z-b • x) :
    a = b := regular_eq h (sub_right_injective e)

#print axioms origin
#print axioms current
end MIPStar.GapFormal.ScalePrice.First.Slot
