import Connes.Phase3Obstruction.CenterVariance

/-! Apply the central shift estimate to both kinds of coordinate charts.
Each coordinate gets an extra 2δ allowance for rotating the indices. -/
namespace MIPStar.Connes.Phase3Obstruction.Variance
open AltPort Crown Crown.Grid ConnesSeven Finset Residue Oriented
set_option maxHeartbeats 850000
set_option maxRecDepth 12000
variable {d : ℕ} {a b x y m n : UnitaryMatrix d} {δ : ℝ} {X : CMatrix d}
variable {c : F → F → F → ℝ} {t : F → F → ℝ}

theorem estimate (p : Chart a b x y δ c t) (hx : matrixOpNorm X ≤ 1)
    (u : all c ≤ 601000) (v : all (fun _ => t) ≤ 76000)
    (h : Near (4*δ) m a) (k : Near (4*δ) n b) :
    disp (ck m n) X^2 ≤
      6*((metric d).dot X (loss x X)+(metric d).dot X (loss y X))+65000000*δ^2 := by
  have l := (firstLine p hx).2
  have r := (secondLine p hx).2
  unfold Skew.factor at l r
  have g := pow_le_pow_left₀ (disp_pos _ _) ((h.comm k).disp hx) 2
  linarith only [l,r,g,shift a b X,sq_nonneg (disp (ck a b) X-32*32*δ),
    Skew.nonneg x X,Skew.nonneg y X,sq_nonneg δ,
    mul_le_mul_of_nonneg_left u (sq_nonneg δ),mul_le_mul_of_nonneg_left v (sq_nonneg δ)]

theorem angle (p : Residue.Close δ (2*δ) x y) (hx : matrixOpNorm X ≤ 1)
    (h : Near (2*δ) m x) (k : Near (2*δ) n y) :
    disp (ck m n) X^2 ≤
      6*((metric d).dot X (loss x X)+(metric d).dot X (loss y X))+65000000*δ^2 := by
  obtain ⟨a,b,w,u,v⟩ := p
  have s := (h.trans u).mono (show 2*δ+2*δ ≤ 4*δ by linarith)
  have q := (k.trans v).mono (show 2*δ+2*δ ≤ 4*δ by linarith)
  rcases w.rel with g|g
  · exact estimate (chart w g u v) hx costs.1 costs.2 s q
  · exact estimate (commuting w g u v) hx (flatCosts.1.trans (by norm_num))
      (flatCosts.2.trans (by norm_num)) s q

#print axioms angle
end MIPStar.Connes.Phase3Obstruction.Variance
