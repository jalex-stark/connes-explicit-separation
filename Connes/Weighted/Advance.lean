module

public import Connes.Weighted.Transit
public import Connes.Weighted.Seed

@[expose] public section
/-! The recutting recurrence for a variable strong target m. If i
is the current exponent, one phase attains every j with
2j ≤ i + m + 10. -/
namespace MIPStar.Connes.Weighted

open ThomGame.Analysis Crown
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {d n i j m p k l : ℕ} {a : ℝ} {B : Base d} {P Q : CMatrix d}

theorem advance_cost (a : ℝ) (hj : 2*j ≤ i+m+10) :
    32 * ((3/4)*budget (m+25) a) * ((4096/3)*budget i a) ≤ (budget j a)^2 := by
  rw [show 32 * ((3/4)*budget (m+25) a) * ((4096/3)*budget i a) =
       2^15 * (budget (m+25) a * budget i a) by ring,
    budget_mul,budget_sq,← pow_two]
  exact budget_shift (sq_nonneg _) (by omega)

theorem Stage.advance [NeZero d] (h : Stage B n P Q (384+k) i (p+1) (l+1))
    (hn : n = 2^22) (hm : m ≤ 5000) (hi : m/2+100 ≤ i) (ht : i ≤ m+9)
    (hc : m+142 ≤ p) (hl : l ≤ m/2+76) (hj : 2*j ≤ i+m+10) :
    ∃ R, Stage B n P R k j p l := by
  have ha := hsNorm_nonneg P
  have u := h.paid.mono (Nat.le_add_right 384 k) (budget_nonneg _ ha)
    (budget_le (n:=m+143) ha (by omega))
  have hu : Q ≤ 1 := sub_nonneg.mp h.proj.one_sub_nonneg
  obtain ⟨v,w⟩ := u.phase hn hm ha h.proj.nonneg hu h.size h.energy ht hi
  have hx := ((sound_block B n).pow 384).pos h.proj.nonneg
  have le : (3/4)*budget (m+25) (hsNorm P) ≤ (4096/3)*budget i (hsNorm P) := by
    linarith only [budget_le (n:=i) (m:=m+25) ha (by omega), budget_nonneg i ha]
  obtain ⟨R,hr,ho,hd,hf⟩ := middle _ h.proj hx v le w
  refine ⟨R, hr, Real.sqrt_le_iff.mpr ⟨budget_nonneg _ ha,hf.trans (advance_cost _ hj)⟩,?_,?_⟩
  · have q := (h.paid.shift (i:=384) (j:=k) le_rfl).recut ho
    rwa [two_mul,budget_double] at q
  · apply (triangle _ Q _).trans
    have step : hsNorm (Q-R) ≤ budget (l+1) (hsNorm P) := by
      apply hd.trans
      rw [← mul_assoc]
      exact budget_scale (m:=12) ha (by norm_num) (by omega)
    exact (add_le_add h.near step).trans_eq (budget_double _ _)

#print axioms Stage.advance
end MIPStar.Connes.Weighted
