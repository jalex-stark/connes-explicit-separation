module

public import Connes.Ease.Move
public import Connes.Ease.Return
public import Connes.Ease.Shift

@[expose] public section
/-! FINITE2 §§7–8 at the coarser regularity tolerances, instantiated for
both the independent lamps and the four-letter presentation. -/
namespace MIPStar.Connes.Ease

open Crown ThomGame.Analysis ConnesSeven Weighted
noncomputable section

variable {d : ℕ} {δ η : ℝ}

theorem push_bound (hd : δ ≤ tiny 42) :
    16*(5*energyTol) + 128*δ ≤ 81*energyTol := by
  norm_num [energyTol,tiny] at hd ⊢
  linarith only [hd]

theorem Independent.control {B : Six d} (g : B.Strong δ) (hd : δ ≤ tiny 42) :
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

/-- Independent-lamp marked estimate, with coarse centrality tolerance. -/
theorem close {B : Six d} (g : B.Unsigned δ η) (hd : δ ≤ tiny 42) (hz : η ≤ tiny 15)
    (u : Regular (fun i => pad d (B.H i)) A)
    (v : Regular (fun i => pad d (B.G i)) D) : Near (1/2) B.g B.l := by
  rw [← Independent.pad_H] at u
  rw [← Independent.pad_G] at v
  have k := Independent.pad_unsigned g
  have t : Near (1/3) (Independent.padded B).g (Independent.padded B).l :=
    (Independent.control k.toStrong hd).marked u v (Independent.padded B).z
      (SixReturn.central k) hz 3 6
  rw [(Independent.pad_mark B).1,(Independent.pad_mark B).2] at t
  exact unpad t

/-- Contradiction on the original, unpadded coordinates. The negative test
is only used here, so extending by identities has not weakened it. -/
theorem impossible {B : Six d} (g : B.Inputs δ η) (hd : δ ≤ tiny 42) (hz : η ≤ tiny 15)
    (u : Regular (fun i => pad d (B.H i)) A)
    (v : Regular (fun i => pad d (B.G i)) D) : False := by
  have h := close g.toUnsigned hd hz u v
  have m := g.bad.symm.trans (h.comm (Near.refl B.l))
  rw [show ck B.l B.l = 1 by rw [ck,mul_inv_cancel]] at m
  unfold Near at m
  change unitaryLength (-1 : UnitaryMatrix d) ≤ _ at m
  rw [unitaryLength_neg_one] at m
  norm_num [tiny] at hz
  linarith only [hz,m]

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

#print axioms close
#print axioms impossible
#print axioms four

end
end MIPStar.Connes.Ease
