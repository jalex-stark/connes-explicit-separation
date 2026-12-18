module

public import Connes.HingeTest

@[expose] public section
/-! HINGE §2. Positive accounting for translated starts. The same
recut and time-shift laws apply as for the original starts. -/
namespace MIPStar.Connes.Hinge
open ThomGame.Analysis Crown Weighted Finset Accel
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {d n k i : ℕ} {X Y : CMatrix d} {B : Base d} {q e : ℝ}

structure Account (B : Base d) (n k : ℕ) (q : ℝ) (X : CMatrix d) : Prop where
  paid : Ledger B n k q X
  extra : Checks B n k q X

def total (B : Base d) (n k : ℕ) : CMatrix d →ₗ[ℝ] ℝ := invoice B n k + scan B n k

namespace Account

theorem mono (h : Account B n k q X) (hi : i ≤ k) (hq : 0 ≤ q) (he : q ≤ e) :
    Account B n i e X :=
  ⟨h.paid.mono hi hq he, fun l hl j =>
    (h.extra l (hl.trans hi) j).trans (pow_le_pow_left₀ hq he _)⟩

theorem shift (h : Account B n k q X) {j : ℕ} (hi : i+j ≤ k) :
    Account B n j q ((Weighted.block B n ^ i) X) := by
  refine ⟨h.paid.shift hi,?_⟩
  intro t ht u
  have v := h.extra (t+i) (by omega) u
  simpa only [probeAt,pow_add,Module.End.mul_apply] using v

variable [NeZero d]

theorem of_total (hp : 0 ≤ X) (h : total B n k X ≤ q^2) :
    Account B n k q X := by
  rw [total,LinearMap.add_apply] at h
  exact ⟨ledger_of_invoice hp ((le_add_of_nonneg_right (scan_pos B n k hp)).trans h),
    checks_of_scan hp ((le_add_of_nonneg_left (invoice_pos B n k hp)).trans h)⟩

theorem recut (h : Account B n k q X) (hy : Y ≤ (4:ℝ) • X) :
    Account B n k (2*q) Y := by
  refine ⟨h.paid.recut hy,?_⟩
  intro i hi j
  apply le_trans _ ((mul_le_mul_of_nonneg_left (h.extra i hi j)
    (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring))
  rw [mul_sum]
  apply sum_le_sum
  intro t _
  have m := (sound_probe B n i j t).mono hy
  rw [← Complex.coe_smul,map_smul,Complex.coe_smul] at m
  exact score_four B m

#print axioms of_total
#print axioms recut
end Account
end
end MIPStar.Connes.Hinge
