module

public import Connes.Weighted.Timing

@[expose] public section
/-! Relative gain at the shorter heat time, for a variable exponent. -/
namespace MIPStar.Connes.Weighted
open ThomGame.Analysis Crown
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {d n k m : ℕ} [NeZero d] {a : ℝ} {B : Base d} {X : CMatrix d}

/-- One block. The three paths are the shears, the five powers from X,
and the five powers from the rotated shear average. -/
theorem Paid.short_gain (hn : n = 2^22) (hm : m ≤ 5000) (h : Paid B n k (budget (m+143) a) X) (ha : 0 ≤ a)
    (hp : 0 ≤ X) (hu : X ≤ 1) (hx : hsNorm X ≤ 2*a) :
    hsNorm (X - block B n X) ≤ 1024*Real.sqrt (cost B.G X) + 2*budget (m+112) a ∧
    Real.sqrt (cost B.G (block B n X)) ≤
      Real.sqrt (cost B.G X)/256 + 2^86 * budget (m+112) a := by
  have v := h.at_track (budget_nonneg _ ha) hp hu
  have hT : AtHeat B.shears n (budget (m+112) a) X := by
    apply short_path hn hm _ _ ha hx
    intro i hi
    obtain ⟨u,y⟩ := v (0,⟨i,Nat.lt_succ_of_lt hi⟩)
    exact u.shortT ha y
  have hX : AtHeat B.powers n (budget (m+112) a) X := by
    apply short_path hn hm _ _ ha hx
    intro i hi
    obtain ⟨u,y⟩ := v (1,⟨i,Nat.lt_succ_of_lt hi⟩)
    exact u.shortH ha y
  have hH : AtHeat B.powers n (budget (m+112) a) (B.middle n X) := by
    rw [← mid_eq]
    apply short_path hn hm _ _ ha (((sound_mid B n).hs X).trans hx)
    intro i hi
    obtain ⟨u,y⟩ := v (2,⟨i,Nat.lt_succ_of_lt hi⟩)
    exact u.shortH ha y
  rw [block_eq]
  apply B.relative_of_heat X (budget_nonneg _ ha) (hn.le.trans (by decide)) hT hX hH
  · obtain ⟨u,y⟩ := v (0,Fin.last _)
    exact u.other y (budget_le ha (by omega)) hT.2
  · obtain ⟨u,y⟩ := v (2,Fin.last _)
    exact u.inverse_small y (budget_nonneg _ ha) (budget_le ha (by omega))

#print axioms Paid.short_gain
end MIPStar.Connes.Weighted
