import Connes.Phase3Obstruction.SundialTape

/-! Check each heat length and next energy by exact natural inequalities.
The first cycle uses the full energy, subsequent cycles have warm starts. -/
namespace MIPStar.Connes.Phase3Obstruction.Sundial
open AltPort Crown Weighted Heat
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
set_option maxHeartbeats 320000
set_option exponentiation.threshold 1024
set_option maxRecDepth 12000
variable {d : ℕ} {B : Six d} {δ : ℝ}

theorem unitEnergy [NeZero d] (B : Six d) (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) :
    Real.sqrt (cost B.G X) ≤ (↑(2^67:ℕ):ℝ)*tiny 67 := by
  rw [cost_egy]
  apply (matrixCoordinateEnergy_sqrt_le_hsNorm B.G X).trans
  apply ((hsNorm_le_matrixOpNorm X).trans hx).trans
  norm_num [tiny]


inductive Schedule : List ℕ → ℕ → Prop where
  | start (k m g v : ℕ) (a : Rates k (2^67) m g)
      (b : g*(137*2^67+900)+120 ≤ v^2) : Schedule [k] v
  | next {ks : List ℕ} {u : ℕ} (s : Schedule ks u) (k m g v : ℕ) (a : Rates k u m g)
      (b : g*(37*u+900)+120 ≤ v^2) : Schedule (k::ks) v

theorem plan : Schedule days 1983 := by
  have t1 := Schedule.start 46 908 58 1082877013921 (by decide) (by decide)
  have t2 := Schedule.next t1 29 836 54 46514388 (by decide) (by decide)
  have t3 := Schedule.next t2 18 787 51 296265 (by decide) (by decide)
  have t4 := Schedule.next t3 13 763 50 23413 (by decide) (by decide)
  have t5 := Schedule.next t4 11 753 49 6519 (by decide) (by decide)
  have t6 := Schedule.next t5 10 748 49 3445 (by decide) (by decide)
  have t7 := Schedule.next t6 9 743 49 2508 (by decide) (by decide)
  have t8 := Schedule.next t7 9 743 49 2143 (by decide) (by decide)
  exact Schedule.next t8 9 743 49 1983 (by decide) (by decide)

theorem run [NeZero d] (a : Ray.Regular B δ) (hd : 1024*δ ≤ tiny 67)
    (gl : Steep.Bound B.powers (5/16*tiny 67)) (X : CMatrix d) (hx : matrixOpNorm X ≤ 1)
    {ks : List ℕ} {v : ℕ} (h : Schedule ks v) :
    matrixOpNorm (tape B ks X) ≤ 1 ∧ Real.sqrt (cost B.G (tape B ks X)) ≤ v*tiny 67 ∧
    cost B.powers (tape B ks X) ≤ 43*(5/16*tiny 67)^2 := by
  induction h with
  | start k m g v b c =>
    rw [last,show tape B [] X = X from rfl]
    exact step a hd gl hx (unitEnergy B X hx) true (Or.inl rfl) b c
  | next s k m g v b c ih =>
    rw [last]
    exact step a hd gl ih.1 ih.2.1 false (Or.inr ih.2.2) b c

theorem sweep [NeZero d] (a : Ray.Regular B δ) (hd : 1024*δ ≤ tiny 67)
    (gl : Steep.Bound B.powers (5/16*tiny 67)) (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) :
    Real.sqrt (cost B.G (tape B days X)) ≤ tiny 56 := by
  apply (run a hd gl X hx plan).2.1.trans
  rw [← tiny_shift 56 11]
  push_cast
  linarith only [tiny_pos 67]

#print axioms plan
#print axioms sweep
end MIPStar.Connes.Phase3Obstruction.Sundial
