module

public import Connes.Accel.LedgerStep

@[expose] public section
/-! Iterating a step with summed errors for 512 blocks lowers the energy root from
2⁻ⁱ to three quarters of 2⁻⁽ᵐ⁺²⁵⁾ on the original scale. Distance
remains bounded by 4096/3 times the initial tolerance. -/
namespace MIPStar.Connes.Accel

open ThomGame.Analysis Crown Weighted
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {d n i k m : ℕ} [NeZero d] {a : ℝ} {B : Base d} {X : CMatrix d}

theorem ledger_path (hn : n = 2^21) (hm : m ≤ 2000)
    (h : Ledger B n k (budget (m+60) a) X) (ha : 0 ≤ a)
    (hp : 0 ≤ X) (hu : X ≤ 1) (hx : hsNorm X ≤ 2*a) :
    Follows B.G (budget (m+61) a) (fun i => (Weighted.block B n ^ i) X) k := by
  intro i hi
  dsimp only
  rw [pow_succ' (Weighted.block B n),Module.End.mul_apply]
  have f := (sound_block B n).pow i
  exact ledger_step hn hm (h.shift (i:=i) (j:=0) (by omega)) ha
    (f.pos hp) (f.le_one hu) ((f.hs X).trans hx)

theorem ledger_phase (h : Ledger B n 512 (budget (m+60) a) X)
    (hn : n = 2^21) (hm : m ≤ 2000) (ha : 0 ≤ a)
    (hp : 0 ≤ X) (hu : X ≤ 1) (hx : hsNorm X ≤ 2*a)
    (hr : Real.sqrt (cost B.G X) ≤ budget i a) (hi : i ≤ m+9)
    (hj : m/2+40 ≤ i) :
    Real.sqrt (cost B.G ((Weighted.block B n ^ 512) X)) ≤ (3/4)*budget (m+25) a ∧
    hsNorm (X - (Weighted.block B n ^ 512) X) ≤ (4096/3)*budget i a := by
  obtain ⟨h₁,h₂⟩ := (ledger_path hn (by omega) h ha hp hu hx).bound (budget_nonneg _ ha)
  simp only [pow_zero,Module.End.one_apply,Nat.cast_ofNat] at h₁ h₂
  constructor
  · have a₁ := mul_le_mul_of_nonneg_left hr (tiny_pos (2*512)).le
    change _ ≤ budget (2*512) (budget i a) at a₁
    rw [budget_apply] at a₁
    have a₂ := a₁.trans (budget_le (n:=m+27) ha (by omega))
    have a₃ := budget_shift (k:=m+26) (n:=m+61) (m:=35) ha (by omega)
    linarith only [h₂,a₂,a₃,budget_double (m+25) a,budget_double (m+26) a]
  · have b := budget_shift (k:=i) (n:=m+61) (m:=52) ha (by omega)
    linarith only [h₁,hr,b,budget_nonneg i ha,budget_nonneg (m+61) ha,
      Real.sqrt_nonneg (cost B.G ((Weighted.block B n ^ 512) X))]

#print axioms ledger_phase
end MIPStar.Connes.Accel
