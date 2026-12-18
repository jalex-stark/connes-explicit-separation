module

public import Connes.DoubleCorners

@[expose] public section
/-! DOUBLE §2. The representatives form the inner magic square.
Their effects can also replace the corresponding effects on all copies. -/
namespace MIPStar.Connes.Double.Middle
open Square Matrix
open Duo (Site edge)
open Mux (Meter)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {w : Roles} {c : Test}
    (s : Middle w c T δ) (r : Reps w)

def magic : Magic T (192*δ) where
  p i := (s.p (r.x i)).obs Prod.fst
  q j := (s.q (r.y j)).obs Prod.fst
  pos := mul_nonneg (by norm_num) s.pos
  test i j a b h := by
    have t := s.along (r.x i) (r.y j) (r.first _ _) (bitA j a)
    rw [r.rx,r.cy] at t
    have v := separate _ _ (bitA j) (bitB j i) a b h t
    exact (mul_le_mul_of_nonneg_left v (show (0:ℝ) ≤ 32 by norm_num)).trans (by linarith)

def mirrorR (i : J) (a : I) :=
  (cut (s.q (r.y 0)) (bitB 0 i)).P (bitA 0 a) *
    (cut (s.q (r.y 1)) (bitB 1 i)).P (bitA 1 a)
def mirrorL (j : J) (b : I) :=
  (cut (s.p (r.x 0)) (bitA j)).P (bitB j 0 b) *
    (cut (s.p (r.x 1)) (bitA j)).P (bitB j 1 b)

theorem first (u : Site) (a : I) :
    Square.Close (12*δ) (((s.p u).post Prod.fst).P a * T) (T * s.mirrorR r (w.row u) a) := by
  have t (j : J) := s.along u (r.y j) (r.first u j) (bitA j a)
  have h := t 0
  have k := t 1
  rw [r.cy] at h k
  rw [mirrorR,← pair]
  exact (join (Meter.proj _ _) (Meter.proj _ _) h k).mono (by linarith)

theorem last (v : Site) (b : I) :
    Square.Close (12*δ) (s.mirrorL r (w.col v) b * T) (T * ((s.q v).post Prod.fst).P b) := by
  have t (i : J) := s.along (r.x i) v (r.last i v) (bitB (w.col v) i b)
  have h := t 0
  have k := t 1
  rw [r.rx] at h k
  rw [mirrorL,← pairB _ (w.col v)]
  exact (join (Meter.proj _ _) (Meter.proj _ _) h k).mono (by linarith)

theorem replace (u v : Site) (a b : I) :
    Square.Close (48*δ)
      (((s.magic r).p (w.row u)).P a * T * ((s.magic r).q (w.col v)).P b)
      (((s.p u).post Prod.fst).P a * T * ((s.q v).post Prod.fst).P b) := by
  have l := s.first r (r.x (w.row u)) a
  have t := s.last r (r.y (w.col v)) b
  rw [r.rx] at l
  rw [r.cy] at t
  have x := (l.trans (s.first r u a).symm).rproj (((s.q (r.y (w.col v))).post Prod.fst).proj b)
  have y := (t.symm.trans (s.last r v b)).lproj (((s.p u).post Prod.fst).proj a)
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc] at y
  exact (x.trans y).mono (by linarith)

#print axioms magic
#print axioms replace
end
end MIPStar.Connes.Double.Middle
