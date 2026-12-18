module

public import Connes.Accel.ScorePath
public import Connes.Accel.Controls
public import Connes.Accel.Base

@[expose] public section
/-! From aggregate charges to the same one-block movement as in the
pointwise argument. The endpoint tests follow from nonnegativity of
the same sums, with no additional charge. -/
namespace MIPStar.Connes.Accel
open ThomGame.Analysis Crown Weighted
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {d n k m : ℕ} [NeZero d] {B : Base d} {X : CMatrix d} {a : ℝ}

theorem ledger_step (hn : n = 2^21) (hm : m ≤ 2000)
    (h : Ledger B n k (budget (m+60) a) X) (ha : 0 ≤ a)
    (hp : 0 ≤ X) (hu : X ≤ 1) (hx : hsNorm X ≤ 2*a) :
    Motion B.G (budget (m+61) a) X (Weighted.block B n X) := by
  have f := h 0 (Nat.zero_le _)
  rw [pow_zero,Module.End.one_apply] at f
  have v := h.at_track (budget_nonneg _ ha) hp hu
  have hT : Estimate B.shears n (budget (m+61) a) X :=
    score_path hn hm B _ X ha hx hp hu (score_shear B) (f 0)
  have hX : Estimate B.powers n (budget (m+61) a) X :=
    score_path hn hm B _ X ha hx hp hu (score_lamp B) (f 1)
  have b := sound_mid B n
  have hH : Estimate B.powers n (budget (m+61) a) (B.middle n X) :=
    score_path hn hm B _ (mid B n X) ha ((b.hs X).trans hx) (b.pos hp) (b.le_one hu)
      (score_lamp B) (f 2)
  have he : 8 * budget (m+60) a ≤ 16 * budget (m+61) a := by
    linarith only [budget_double (m+60) a,budget_nonneg (m+61) ha]
  apply base_motion B X hn.le (budget_nonneg _ ha) hX hT hH
  · obtain ⟨u,y⟩ := v (0,Fin.last _)
    exact turn_other (B:=B) (fun i => u (.inl i)) y he hT.root
  · obtain ⟨u,y⟩ := v (2,Fin.last _)
    exact inverse_small (B:=B) (fun i => u (.inr (.inl i))) y
      (mul_nonneg (by norm_num) (budget_nonneg _ ha)) he

#print axioms ledger_step
end MIPStar.Connes.Accel
