import Connes.SixReturn.Main
import Deprecated.Connes.SixReturn.Reverse
import Deprecated.Connes.SixReturn.Pad

/-! Declarations formerly in `Connes.SixReturn.Main` that no main theorem uses. -/

/-! The six independent unitaries, with a separate coarse tolerance for z.
No negative relation is transported to the padded coordinates. -/
namespace MIPStar.Connes.SixReturn

open Crown AltPort ConnesSeven Weighted
noncomputable section

variable {d : ℕ} {δ η : ℝ} {B : Six d}

/-- Inverse-action control is needed only for the strong relations. -/
theorem control (g : B.Strong δ) (hd : 4096*δ ≤ tol) : Control B.H B.G 5 6 81 := by
  refine ⟨by norm_num,by norm_num,by norm_num,?_,?_⟩
  · intro i
    fin_cases i
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩
  · intro X hx h j i
    have small : B.Small X (5*tol) := h
    exact (small.propagate g hx j i).trans (by linarith only [hd,tol_pos])

variable [NeZero d]

/-- The finite estimate before padding. Only the last term depends on η. -/
theorem marked {A D : StarSubalgebra ℂ (CMatrix d)}
    (g : B.Unsigned δ η) (hd : 4096*δ ≤ tol) (u : Regular B.H A) (v : Regular B.G D) :
    Near (2^30 * scale 5 6 81 + 2048*(3*η)) B.g B.l :=
  (control g.toStrong hd).marked u v B.z (central g) 3 6

variable {A D : StarSubalgebra ℂ (CMatrix (Move.size d))}

/-- The coarse threshold 2^-15 already suffices after removing the common padding. -/
theorem close_coarse (g : B.Unsigned δ η) (hd : 4096*δ ≤ tol) (hz : η ≤ tiny 15)
    (u : Regular (fun i => Move.pad d (B.H i)) A)
    (v : Regular (fun i => Move.pad d (B.G i)) D) : Near (1/2) B.g B.l := by
  rw [← pad_H B] at u
  rw [← pad_G B] at v
  have k := marked (pad_unsigned g) hd u v
  rw [(pad_mark B).1, (pad_mark B).2] at k
  apply unpad
  apply k.mono
  norm_num [tiny,scale,tol] at hz ⊢
  linarith only [hz]

/-- The original tolerance budget is a special case. -/
theorem close (g : B.Unsigned δ η) (hd : 4096*δ ≤ tol) (hz : 4096*η ≤ tol)
    (u : Regular (fun i => Move.pad d (B.H i)) A)
    (v : Regular (fun i => Move.pad d (B.G i)) D) : Near (1/2) B.g B.l := by
  apply close_coarse g hd _ u v
  norm_num [tol,tiny] at hz ⊢
  linarith only [hz]

/-- Use the original negative constraint on the unpadded coordinates. -/
theorem impossible_coarse (g : B.Inputs δ η) (hd : 4096*δ ≤ tol) (hz : η ≤ tiny 15)
    (u : Regular (fun i => Move.pad d (B.H i)) A)
    (v : Regular (fun i => Move.pad d (B.G i)) D) : False := by
  have h := close_coarse g.toUnsigned hd hz u v
  have m := g.bad.symm.trans (h.comm (Near.refl B.l))
  rw [show ck B.l B.l = 1 by rw [ck,mul_inv_cancel]] at m
  unfold Near at m
  change unitaryLength (-1 : UnitaryMatrix d) ≤ _ at m
  rw [unitaryLength_neg_one] at m
  norm_num [tiny] at hz
  linarith only [hz,m]

/-- Contradiction at the requested strong and coarse tolerances. -/
theorem impossible (g : B.Inputs (tiny 5000) (tiny 100))
    (u : Regular (fun i => Move.pad d (B.H i)) A)
    (v : Regular (fun i => Move.pad d (B.G i)) D) : False :=
  impossible_coarse g (budget (by decide)) (tiny_anti (by decide)) u v

#print axioms control
#print axioms marked
#print axioms close_coarse
#print axioms close
#print axioms impossible_coarse
#print axioms impossible

end
end MIPStar.Connes.SixReturn
