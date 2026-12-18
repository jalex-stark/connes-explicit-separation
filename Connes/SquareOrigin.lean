module

public import Connes.SquareFourier

@[expose] public section
/-! SQUARES §3.1. The same large corner serves as source and target
for all words. We only use triangle inequalities for the lower bound. -/
namespace MIPStar.Connes.Square.Magic

open ThomGame.Analysis Matrix Finset
noncomputable section
variable {d k : ℕ} {ε : ℝ} {T : Rect d k}

variable (g : Magic T ε)

theorem from_zero (i : I) :
    Step (32*ε) (g.atC 0) (g.atC i) (g.F i) (g.B i) := by
  simpa only [plus_zero] using g.shift_step i 0

theorem to_zero (i : I) :
    Step (32*ε) (g.atC i) (g.atC 0) (g.F i) (g.B i) := by
  simpa only [plus_self] using g.shift_step i i

theorem all_corners : ∑ i, g.atC i = T := by
  simp only [atC,← Matrix.sum_mul,Obs.Etotal,Matrix.one_mul]

theorem size_le (i : I) : size (g.atC i) ≤ size (g.atC 0) + 32*ε := by
  have h := Close.bound (g.to_zero i)
  rwa [size,size,L,R,rectHSNorm_unitary_mul,rectHSNorm_mul_unitary] at h

/-- Lower bound before normalizing the rectangular matrix. -/
theorem origin (ht : size T = 1) (hε : 256*ε ≤ 1) : 1/8 ≤ size (g.atC 0) := by
  have h := (size_sum univ g.atC).trans (Finset.sum_le_sum (fun i _ => g.size_le i))
  rw [all_corners, ht, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat] at h
  linarith only [h,hε]

#print axioms origin

end
end MIPStar.Connes.Square.Magic
