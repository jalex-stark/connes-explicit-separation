module

public import Connes.Accel.Score
public import Connes.Accel.SharpCharge

@[expose] public section
/-! Sum the two weighted gap estimates along all future blocks.
The count only includes intermediate matrices, since the test measure
at each one has total mass at most 11. -/
namespace MIPStar.Connes.Accel

open ThomGame.Analysis Crown Weighted Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {d n k : ℕ} {X D : CMatrix d} {B : Base d} {e θ : ℝ}

abbrev Stop (n k : ℕ) := Fin (k+1) × Track n

/-- Sum the given linear functional along the blocks before specializing
it to the certificate. -/
def invoiceFor (B : Base d) (n k : ℕ) (p : CMatrix d →ₗ[ℝ] ℝ) : CMatrix d →ₗ[ℝ] ℝ :=
  ∑ s : Stop n k, p.comp
    ((track B s.2 * (Weighted.block B n ^ s.1.val)).restrictScalars ℝ)

private theorem invoiceFor_eq (B : Base d) (n k : ℕ) (p : CMatrix d →ₗ[ℝ] ℝ)
    (X : CMatrix d) :
    invoiceFor B n k p X = ∑ s : Stop n k,
      p (track B s.2 ((Weighted.block B n ^ s.1.val) X)) := by
  rw [invoiceFor, LinearMap.sum_apply]
  rfl

def invoice (B : Base d) (n k : ℕ) : CMatrix d →ₗ[ℝ] ℝ :=
  invoiceFor B n k (score B)

theorem invoice_eq (B : Base d) (n k : ℕ) (X : CMatrix d) :
    invoice B n k X = ∑ s : Stop n k,
      score B (track B s.2 ((Weighted.block B n ^ s.1.val) X)) :=
  invoiceFor_eq B n k (score B) X

theorem invoice_count :
    (Fintype.card (Stop (2^21) 5120):ℝ) * (11 *
      (2*(10500000*2)^2 + 8*(5121*((720*2^21+2)*2^2)))) ≤ 2^89 := by
  simp only [Stop,Track,Fintype.card_prod,Fintype.card_fin]
  norm_num

variable [NeZero d]

theorem invoice_pos (B : Base d) (n k : ℕ) (hx : 0 ≤ X) :
    0 ≤ invoice B n k X := by
  rw [invoice_eq]
  exact sum_nonneg fun s _ => score_pos B
    ((sound_track B s.2).pos (((sound_block B n).pow s.1.val).pos hx))

theorem score_cost (t : Tested B D e) (hd : IsSelfAdjoint D) (v : Stop n k) :
    score B (track B v.2 ((Weighted.block B n ^ v.1.val) (D^2))) ≤
      11*(2*e^2 + 8*((k+1:ℝ)*bill B D n)) := by
  have hb : 0 ≤ bill B D n := by
    have h₁ := cost_pos B.shears D
    have h₂ := cost_pos B.powers D
    unfold bill
    positivity
  apply score_le B (by positivity)
  intro s
  exact point_cost t hd (n:=n) (k:=k) (v.1,v.2,s)

theorem invoice_cost (t : Tested B D e) (hd : IsSelfAdjoint D) (n k : ℕ) :
    invoice B n k (D^2) ≤ (Fintype.card (Stop n k):ℝ) *
      (11*(2*e^2 + 8*((k+1:ℝ)*bill B D n))) := by
  rw [invoice_eq]
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    sum_le_sum (s:=univ) fun v (_ : v ∈ (univ : Finset (Stop n k))) => score_cost t hd v

theorem Raw.invoice_bound (h : Raw B D (2*θ)) (hd : IsSelfAdjoint D) :
    invoice B (2^21) 5120 (D^2) ≤ 2^89 * θ^2 := by
  apply (invoice_cost h.tested hd _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right invoice_count (sq_nonneg θ))
  rw [mul_assoc (Fintype.card _ : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have t := h.bill_bound (2^21)
  rw [Nat.cast_pow,Nat.cast_ofNat] at t
  rw [Nat.cast_ofNat]
  linarith only [t]

#print axioms Raw.invoice_bound
end
end MIPStar.Connes.Accel
