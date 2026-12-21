import Connes.Ease.Main
import Deprecated.Connes.Ease.Shift

/-! Declarations formerly in `Connes.Ease.Main` that no main theorem uses. -/

/-! FINITE2 §§7–8 at the coarser regularity tolerances, instantiated for
both the independent lamps and the four-letter presentation. -/
namespace MIPStar.Connes.Ease

open Crown AltPort ConnesSeven Weighted
noncomputable section

variable {d : ℕ} {δ η : ℝ}

theorem Four.control {B : Base d} (g : B.Inputs δ) (hd : δ ≤ tiny 42) :
    Control B.H B.G := by
  constructor
  · intro i
    fin_cases i
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩
  · intro X hx h j i
    have small : B.Small X (5*energyTol) := h
    exact (small.propagate g hx j i).trans (push_bound hd)

variable [NeZero d] {A D : StarSubalgebra ℂ (CMatrix (size d))}

/-- Marked estimate for the four-letter generator presentation. -/
theorem four {B : Base d} (g : B.Inputs δ) (hd : δ ≤ tiny 42)
    (u : Regular (fun i => pad d (B.H i)) A)
    (v : Regular (fun i => pad d (B.G i)) D) : Near (1/2) B.g B.l := by
  rw [← Four.pad_H] at u
  rw [← Four.pad_G] at v
  have k := Four.inputs g
  have t : Near (1/3) (Four.padded B).g (Four.padded B).l :=
    (Four.control k hd).marked u v (Four.padded B).z k.cube
      (hd.trans (tiny_anti (by decide))) 3 6
  rw [(Four.pad_mark B).1,(Four.pad_mark B).2] at t
  exact unpad t

#print axioms four

end
end MIPStar.Connes.Ease
