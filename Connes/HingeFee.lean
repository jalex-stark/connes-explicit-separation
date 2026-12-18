module

public import Connes.HingePot
public import Connes.HingeAccount

@[expose] public section
/-! HINGE §2. Total price of all observations including those at
conjugate points. -/
namespace MIPStar.Connes.Hinge
open ThomGame.Analysis Crown Weighted Finset Accel FiveSharp
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {d n k i : ℕ} [NeZero d] {D : CMatrix d} {B : Base d} {e a : ℝ}

def single (B : Base d) (D : CMatrix d) (n k : ℕ) (e a : ℝ) : ℝ :=
  11*(2*e^2 + 8*((2*k+1:ℝ)*bill B D n + 4*a^2))

theorem probe_cost (u : Tested B D e) (hd : IsSelfAdjoint D)
    (ha : ∀ j, disp (B.G j) D ≤ a) (hi : i ≤ k) (j : Fin 4) (t : Fin (n+1)) :
    scoreAt B (probeAt B n i j t (D^2)) ≤ single B D n k e a := by
  have b := bill_pos B D n
  apply score_le B (by positivity)
  intro s
  let z := tests B s
  have h : WeightedNear D e z.1 z.2 := tested_iff.mp u s
  have m : price z.1 z.2 (D^2) ≤ e^2 := by
    rw [price_sq _ _ hd]
    exact pow_le_pow_left₀ (hsNorm_nonneg _) h _
  have a0 : disp (out B j) D ≤ a := by rw [out,disp_inv]; exact ha _
  have w := (mixed_probe B n i j t).price_le hd z.1 z.2
  apply w.trans
  linarith only [pot_probe hi B D j t,m,pow_le_pow_left₀ (disp_pos _ _) a0 2]

theorem scan_cost (u : Tested B D e) (hd : IsSelfAdjoint D)
    (ha : ∀ j, disp (B.G j) D ≤ a) (n k : ℕ) :
    scan B n k (D^2) ≤ ((k+1:ℝ)*(4*((n+1:ℝ)*single B D n k e a))) := by
  rw [scan_eq]
  have w : scan B n k (D^2) ≤
      ∑ _ : Fin (k+1), ∑ _ : Fin 4, ∑ _ : Fin (n+1), single B D n k e a := by
    rw [scan_eq]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun t _ =>
      probe_cost u hd ha (Nat.le_of_lt_succ i.isLt) j t
  rw [scan_eq] at w
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using w

theorem total_bound (u : Tested B D e) (hd : IsSelfAdjoint D)
    (ha : ∀ j, disp (B.G j) D ≤ a) (n k : ℕ) :
    total B n k (D^2) ≤ 7*(k+1:ℝ)*(n+1:ℝ)*single B D n k e a := by
  have h := invoice_cost u hd n k
  simp only [Stop,Track,Fintype.card_prod,Fintype.card_fin,
    Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] at h
  have v := scan_cost u hd ha n k
  rw [total,LinearMap.add_apply]
  apply (add_le_add h v).trans
  have w : 11*(2*e^2 + 8*((k+1:ℝ)*bill B D n)) ≤ single B D n k e a := by
    unfold single
    linarith only [sq_nonneg a,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (bill_pos B D n)]
  exact (add_le_add (mul_le_mul_of_nonneg_left w (by positivity)) le_rfl).trans_eq (by ring)

#print axioms total_bound
end
end MIPStar.Connes.Hinge
