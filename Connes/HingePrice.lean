module

public import Connes.HingeFee

@[expose] public section
/-! HINGE §2. The charge is bounded by 2^80 times the original
rectangular error squared for five cuts of nine blocks. -/
namespace MIPStar.Connes.Hinge
open ThomGame.Analysis Crown Accel Weighted
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {d : ℕ} [NeZero d] {B : Base d} {D : CMatrix d} {θ : ℝ}

theorem total_price (h : Raw B D (2*θ)) (hd : IsSelfAdjoint D) :
    total B (2^18) 45 (D^2) ≤ 2^80 * θ^2 := by
  apply (total_bound h.tested hd h.moveG _ _).trans
  have t := h.bill_bound (2^18)
  unfold single
  rw [Nat.cast_pow,Nat.cast_ofNat] at t
  rw [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat]
  linarith only [t,sq_nonneg θ]

theorem positive (B : Base d) (n k : ℕ) (X : CMatrix d) (hx : 0 ≤ X) :
    0 ≤ total B n k X :=
  add_nonneg (invoice_pos B n k hx) (scan_pos B n k hx)

#print axioms total_price
end MIPStar.Connes.Hinge
