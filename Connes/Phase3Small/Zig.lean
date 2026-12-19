import Connes.Phase3Small.Snap

/-! Direct transposition through the first row. For a different column,
two four-step paths reach one common signed corner word. The three
columns contribute the signs of their three parity laws. -/
namespace MIPStar.Connes.Phase3Small.Snap
open Square AltPort Matrix
noncomputable section
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} (g : Snap T ε)
variable {i h j m n : J}

theorem left_four (a : Third i 0 h) (b : Third j m n) :
    Square.Close (4*ε) (L (g.u i j) (L (g.u 0 m) T))
      (pm (odd n) • L (g.u i m) (L (g.u h n) (R (g.v 0 j) T))) := by
  have w := (Square.Close.L (g.mate 0 j) (g.u 0 n)).trans
    (by rw [LR]; exact Square.Close.R (g.mate 0 n) (g.v 0 j))
  rw [← L_mul,g.row (cycle (cycle b))] at w
  have x := w.L (g.u i j)
  have y := (((Square.Close.R (g.mate i n) (g.v 0 n)).R (g.v 0 j)).L (g.u i m))
  rw [← LR,← LR,← L_mul,g.row (cycle b),← R_mul (g.v i n) (g.v 0 n),g.col a,act] at y
  have z := (((Square.Close.symm (g.mate h n)).R (g.v 0 j)).L (g.u i m)).pm (odd n)
  rw [← LR] at z
  simp only [R,Matrix.smul_mul,L,Matrix.mul_smul] at y
  exact ((x.trans y).trans z).mono (by linarith)

theorem right_four (a : Third i 0 h) (b : Third j m n) :
    Square.Close (4*ε) (L (g.u 0 m) (R (g.v i j) T))
      (pm (odd m ^^ odd j) • L (g.u i m) (L (g.u h n) (R (g.v 0 j) T))) := by
  have x := Square.Close.R (g.mate 0 m) (g.v i j)
  rw [← LR] at x
  have y := ((Square.Close.symm (g.mate i m)).R (g.v h m)).trans
    (by rw [← LR]; exact Square.Close.L (Square.Close.symm (g.mate h m)) (g.u i m))
  rw [← R_mul,g.col (flip (cycle (cycle a))),act] at y
  have z := (y.R (g.v i j)).pm (odd m)
  rw [R,Matrix.smul_mul,smul_smul,pm_sq,one_smul,← LR,← LR] at z
  have q := (((Square.Close.R (g.mate h j) (g.v i j)).L (g.u h n)).L (g.u i m))
  rw [← LR,← L_mul (g.u h n) (g.u h j),g.row (cycle (cycle b)),← R_mul,g.col (cycle (cycle a)),act] at q
  have r := q.pm (odd m)
  simp only [L,Matrix.mul_smul,smul_smul,← pm_xor] at r
  exact ((x.trans z).trans r).mono (by linarith)

theorem crossed (hi : i ≠ 0) (hj : j ≠ m) :
    Square.Close (8*ε) (L (g.u i j) (L (g.u 0 m) T))
      (pm true • L (g.u 0 m) (R (g.v i j) T)) := by
  obtain ⟨h,a⟩ := other i 0 hi
  obtain ⟨n,b⟩ := other j m hj
  have y := (g.right_four a b).pm true
  rw [smul_smul,← pm_xor,
    (by decide : ∀ j m n, Third j m n → (true ^^ (odd m ^^ odd j)) = odd n) j m n b] at y
  exact ((g.left_four a b).trans y.symm).mono (by linarith)

theorem parallel (i j : J) :
    Square.Close (3*ε) (L (g.u i j) (L (g.u 0 j) T))
      (L (g.u 0 j) (R (g.v i j) T)) := by
  have w := (g.mate i j).comp (g.mate 0 j)
  have e : g.v i j * g.v 0 j = g.v 0 j * g.v i j := (g.q j).spin_comm _ _
  rw [Step,L_mul,e,R_mul] at w
  have t := Square.Close.R (g.mate 0 j) (g.v i j)
  rw [← LR] at t
  exact (w.trans t.symm).mono (by linarith)

#print axioms crossed
#print axioms parallel
end
end MIPStar.Connes.Phase3Small.Snap
