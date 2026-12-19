import Connes.Phase3Small.BitLift

/-! Weighted spin comparisons. The cost of a nonparallel crossing
is the sum over the other eight cells. In the Fourier combination
the shifted cell cancels from the bound. -/
namespace MIPStar.Connes.Phase3Small
open Square Matrix AltPort Finset
open Win (sign colsign)
open Snap (Third cycle flip odd act other)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε A B C : ℝ}

def colCost (ρ : J → J → ℝ) (j : J) := ∑ i, ρ i j
def rowCost (ρ : J → J → ℝ) := ∑ j, ρ 0 j
def massCost (ρ : J → J → ℝ) := ∑ j, colCost ρ j

/-- A bounds a corner shift, B a first-row selector, and C the error
of identifying either noninitial row with a fixed shift. -/
structure Gauge (g : Snap T ε) (A B C : ℝ) where
  ρ : J → J → ℝ
  a : 0 ≤ A
  b : 0 ≤ B
  c : 0 ≤ C
  mate : ∀ i j, Step (ρ i j) T T (g.u i j) (g.v i j)
  shift : ∀ j, massCost ρ + ρ 0 j ≤ 2*A
  keep : ∀ j s, Square.Close B ((g.p 0).pick (fun i => decide (sign i j = s))*T)
    (T*(g.q j).pick (fun i => decide (colsign i j 0 = s)))
  fix : ∀ j, colCost ρ j + rowCost ρ / 2 ≤ C

namespace Gauge
variable {g : Snap T ε} (r : Gauge g A B C)
variable {i h j m n : J}

theorem row_sum (f : J → ℝ) (q : Third j m n) :
    ∑ z, f z = f j + f m + f n := by
  rw [(by decide : ∀ i j m : J, Third i j m → univ = ({i,j,m} : Finset J)) _ _ _ q,
    sum_insert (by simp [q.1,q.2.2]),sum_insert (by simp [q.2.1]),sum_singleton,add_assoc]

theorem left_four (a : Third i 0 h) (b : Third j m n) :
    Square.Close (r.ρ 0 j+r.ρ 0 n+r.ρ i n+r.ρ h n) (L (g.u i j) (L (g.u 0 m) T))
      (pm (odd n) • L (g.u i m) (L (g.u h n) (R (g.v 0 j) T))) := by
  have w := (Square.Close.L (r.mate 0 j) (g.u 0 n)).trans
    (by rw [LR]; exact Square.Close.R (r.mate 0 n) (g.v 0 j))
  rw [← L_mul,g.row (cycle (cycle b))] at w
  have x := w.L (g.u i j)
  have y := (((Square.Close.R (r.mate i n) (g.v 0 n)).R (g.v 0 j)).L (g.u i m))
  rw [← LR,← LR,← L_mul,g.row (cycle b),← R_mul (g.v i n) (g.v 0 n),g.col a,act] at y
  have z := (((Square.Close.symm (r.mate h n)).R (g.v 0 j)).L (g.u i m)).pm (odd n)
  rw [← LR] at z
  simp only [R,Matrix.smul_mul,L,Matrix.mul_smul] at y
  exact ((x.trans y).trans z).mono (by linarith)

theorem right_four (a : Third i 0 h) (b : Third j m n) :
    Square.Close (r.ρ 0 m+r.ρ i m+r.ρ h m+r.ρ h j) (L (g.u 0 m) (R (g.v i j) T))
      (pm (odd m ^^ odd j) • L (g.u i m) (L (g.u h n) (R (g.v 0 j) T))) := by
  have x := Square.Close.R (r.mate 0 m) (g.v i j)
  rw [← LR] at x
  have y := ((Square.Close.symm (r.mate i m)).R (g.v h m)).trans
    (by rw [← LR]; exact Square.Close.L (Square.Close.symm (r.mate h m)) (g.u i m))
  rw [← R_mul,g.col (flip (cycle (cycle a))),act] at y
  have z := (y.R (g.v i j)).pm (odd m)
  rw [R,Matrix.smul_mul,smul_smul,pm_sq,one_smul,← LR,← LR] at z
  have q := (((Square.Close.R (r.mate h j) (g.v i j)).L (g.u h n)).L (g.u i m))
  rw [← LR,← L_mul (g.u h n) (g.u h j),g.row (cycle (cycle b)),← R_mul,g.col (cycle (cycle a)),act] at q
  have r := q.pm (odd m)
  simp only [L,Matrix.mul_smul,smul_smul,← pm_xor] at r
  exact ((x.trans z).trans r).mono (by linarith)

theorem crossed (hi : i ≠ 0) (hj : j ≠ m) :
    Square.Close (massCost r.ρ - r.ρ i j) (L (g.u i j) (L (g.u 0 m) T))
      (pm true • L (g.u 0 m) (R (g.v i j) T)) := by
  obtain ⟨h,a⟩ := other i 0 hi
  obtain ⟨n,b⟩ := other j m hj
  have y := (r.right_four a b).pm true
  rw [smul_smul,← pm_xor,
    (by decide : ∀ j m n, Third j m n → (true ^^ (odd m ^^ odd j)) = odd n) j m n b] at y
  exact ((r.left_four a b).trans y.symm).mono (by
    rw [massCost,row_sum _ b,colCost,colCost,colCost,row_sum _ a,row_sum _ a,row_sum _ a]
    linarith)

theorem parallel (i j : J) :
    Square.Close (r.ρ i j + 2*r.ρ 0 j) (L (g.u i j) (L (g.u 0 j) T))
      (L (g.u 0 j) (R (g.v i j) T)) := by
  have w := (r.mate i j).comp (r.mate 0 j)
  have e : g.v i j * g.v 0 j = g.v 0 j * g.v i j := (g.q j).spin_comm _ _
  rw [Step,L_mul,e,R_mul] at w
  have t := Square.Close.R (r.mate 0 j) (g.v i j)
  rw [← LR] at t
  exact (w.trans t.symm).mono (by linarith)

def charge (i j m : J) :=
  if j = m then r.ρ i j + 2*r.ρ 0 j else massCost r.ρ - r.ρ i j

theorem charges (i j : J) :
    r.ρ i j + (r.charge i j 0 + r.charge i j 1 + r.charge i j 2) =
      2*(massCost r.ρ + r.ρ 0 j) := by
  fin_cases j <;> simp +decide [charge] <;> ring

theorem term (i : J) (hi : i ≠ 0) (j : J) (a : I) (m : J) :
    Square.Close (r.charge i j m)
      (pm (ch a m) • L (g.u i j) (L (g.u 0 m) T))
      (pm (ch (plus (move j) a) m) • L (g.u 0 m) (R (g.v i j) T)) := by
  have w : Square.Close (r.charge i j m) (L (g.u i j) (L (g.u 0 m) T))
      (pm (ch (move j) m) • L (g.u 0 m) (R (g.v i j) T)) := by
    rw [(by decide : ∀ j m, ch (move j) m = decide (j ≠ m)) j m,charge]
    by_cases h : j=m
    · subst m
      simp only [ne_eq,not_true_eq_false,decide_false,
        show pm false = 1 from rfl,one_smul]
      exact r.parallel i j
    rw [if_neg h,decide_eq_true h]
    exact r.crossed hi h
  have v := w.pm (ch a m)
  rw [smul_smul,mul_comm (pm _) (pm _),← pm_xor,ch_plus] at v
  exact v

include r in
theorem relay (i : J) (hi : i ≠ 0) (j : J) (a : I) :
    Step (A) (g.atC a) (g.atC (plus (move j) a)) (g.u i j) (g.v i j) := by
  apply close_four
  rw [Snap.atC,Snap.atC,L,R,Matrix.mul_assoc _ T,← Matrix.mul_smul,Obs.expand_apply,Obs.expand_apply]
  rw [Matrix.mul_add,Matrix.mul_sum,Fin.sum_univ_three,Fin.sum_univ_three]
  simp only [Matrix.mul_smul]
  have h := (Square.Close.add (r.mate i j) (((r.term i hi j a 0).add
    (r.term i hi j a 1)).add (r.term i hi j a 2)))
  exact h.mono (by rw [r.charges]; linarith only [r.shift j])

include r in
theorem shift_step (i j : I) :
    Step (A) (g.atC j) (g.atC (plus i j)) (g.F i) (g.B i) := by
  rcases (by decide : ∀ i : I, i=0 ∨ ∃ m, i=move m) i with rfl|⟨m,rfl⟩
  · rw [plus_flip,plus_zero,g.F_zero,show g.B 0 = 1 from rfl]
    exact (Step.one _).mono (by linarith only [r.a])
  rw [g.B_move,Snap.F,Obs.shift_move]
  exact r.relay 1 (by decide) m j

include r in
theorem to_zero (i : I) : Step (A) (g.atC i) (g.atC 0) (g.F i) (g.B i) := by
  simpa only [plus_self] using r.shift_step i i

include r in
theorem size_le (i : I) : size (g.atC i) ≤ size (g.atC 0) + A := by
  have h := Square.Close.bound (r.to_zero i)
  rwa [size,size,L,R,rectHSNorm_unitary_mul,rectHSNorm_mul_unitary] at h

#print axioms crossed
#print axioms relay
#print axioms shift_step
end Gauge
end
end MIPStar.Connes.Phase3Small
