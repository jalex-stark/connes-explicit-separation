import scratch.connes.Accel.TotalPath
import scratch.connes.Accel.Base

/-! From aggregate charges to the same one-block movement as in the
pointwise argument. The endpoint tests follow from nonnegativity of
the same sums, with no additional charge. -/
namespace MIPStar.Connes.Accel
open AltPort Crown Weighted
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {d n k m : ℕ} [NeZero d] {B : Base d} {X : CMatrix d} {a : ℝ}

theorem aggregate_step (hn : n = 2^21) (hm : m ≤ 2000)
    (h : Mass B n k (budget (m+60) a) X) (ha : 0 ≤ a)
    (hp : 0 ≤ X) (hu : X ≤ 1) (hx : hsNorm X ≤ 2*a) :
    Motion B.G (budget (m+61) a) X (Weighted.block B n X) := by
  have f := h 0 (Nat.zero_le _)
  rw [pow_zero,Module.End.one_apply] at f
  have v := (h.paid hp).at_track (budget_nonneg _ ha) hp hu
  have hT : Estimate B.shears n (budget (m+61) a) X :=
    total_path hn hm B _ X ha hx hp hu tested_shears (f 0)
  have hX : Estimate B.powers n (budget (m+61) a) X :=
    total_path hn hm B _ X ha hx hp hu (fun t _ p => tested_powers t p) (f 1)
  have b := sound_mid B n
  have hH : Estimate B.powers n (budget (m+61) a) (B.middle n X) :=
    total_path hn hm B _ (mid B n X) ha ((b.hs X).trans hx) (b.pos hp) (b.le_one hu)
      (fun t _ p => tested_powers t p) (f 2)
  have he : budget (m+60) a ≤ 16 * budget (m+61) a := by
    linarith only [budget_double (m+60) a,budget_nonneg (m+61) ha]
  apply base_motion B X hn.le (budget_nonneg _ ha) hX hT hH
  · obtain ⟨u,y⟩ := v (0,Fin.last _)
    exact u.other y he hT.root
  · obtain ⟨u,y⟩ := v (2,Fin.last _)
    exact u.inverse_small y (budget_nonneg _ ha) he

#print axioms aggregate_step
end MIPStar.Connes.Accel
