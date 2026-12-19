import Connes.Phase3Wing.TwillGauge

/-! For two distinct copies of a row, the four comparisons used to
transfer their two bits have total cost at most twice the input error.
If the copies agree the transfer is exact. -/
namespace MIPStar.Connes.Phase3Wing.Twill
open Square Matrix AltPort Finset Mux Phase3Small Phase3Gap
open Tradeoff.SingleRect (cut' pair' pairB')
open Double (bitA bitB)
open Links (mirrorA mirrorB)
noncomputable section
variable {d k : ℕ} {X Y A B : Type} [Fintype X] [Fintype Y]
  [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {T : Rect d k} {δ : ℝ} {g : Grid X Y}
  {P : X → Meter (I × A) d} {Q : Y → Meter (I × B) k}

theorem two {Z : Type} [Fintype Z] (f : Z → ℝ) (hp : ∀ x, 0 ≤ f x)
    {x y : Z} (h : x ≠ y) : f x + f y ≤ ∑ i, f i := by
  classical
  have e := sum_le_sum_of_subset_of_nonneg (f:=f) (subset_univ ({x,y} : Finset Z))
    (fun i _ _ => hp i)
  simpa [h] using e

theorem join {U V : M d} {R S : M k} {a b : ℝ}
    (p : IsStarProjection U) (q : IsStarProjection S)
    (h : Square.Close a (U*T) (T*R)) (l : Square.Close b (V*T) (T*S)) :
    Square.Close (a+b) (U*V*T) (T*(R*S)) := by
  rw [Matrix.mul_assoc,← Matrix.mul_assoc T]
  have s := l.lproj p
  rw [← Matrix.mul_assoc _ T] at s
  exact (s.trans (h.rproj q)).mono (add_comm _ _).le

namespace Rates
variable (s : Rates g P Q T δ)

theorem four {u v : X} {w z : Y} (hx : u ≠ v) (hy : w ≠ z) :
    s.u u w + s.u u z + (s.u v w + s.u v z) ≤ 2*δ := by
  have l := two (fun i => s.u u i ^ 2) (fun _ => sq_nonneg _) hy
  have r := two (fun i => s.u v i ^ 2) (fun _ => sq_nonneg _) hy
  have a := two (fun i => ∑ j, s.u i j ^ 2) (fun _ => sum_nonneg fun _ _ => sq_nonneg _) hx
  have h := (add_le_add l r).trans (a.trans s.energy)
  nlinarith only [h,s.pos,sq_nonneg δ,sq_nonneg (s.u u w-s.u u z),
    sq_nonneg (s.u v w-s.u v z),sq_nonneg (s.u u w+s.u u z-(s.u v w+s.u v z))]

theorem first (x : X) (a : I) :
    Square.Close (s.u x (g.y 0)+s.u x (g.y 1))
      (((P x).post Prod.fst).P a * T) (T * mirrorB Q g (g.r x) a) := by
  have h := s.step x (g.y 0) (bitA 0 a)
  have k := s.step x (g.y 1) (bitA 1 a)
  rw [g.cy] at h k
  rw [mirrorB,← pair']
  exact join (Meter.proj _ _) (Meter.proj _ _) h k

theorem last (y : Y) (b : I) :
    Square.Close (s.u (g.x 0) y+s.u (g.x 1) y)
      (mirrorA P g (g.c y) b * T) (T * ((Q y).post Prod.fst).P b) := by
  have h := s.step (g.x 0) y (bitB (g.c y) 0 b)
  have k := s.step (g.x 1) y (bitB (g.c y) 1 b)
  rw [g.rx] at h k
  rw [mirrorA,← pairB' _ (g.c y)]
  exact join (Meter.proj _ _) (Meter.proj _ _) h k

include s
theorem copyL (x : X) (a : I) :
    Square.Close (2*δ) (((P (g.x (g.r x))).post Prod.fst).P a * T)
      (((P x).post Prod.fst).P a * T) := by
  by_cases z : g.x (g.r x) = x
  · rw [z]
    exact (Square.Close.refl _).mono (mul_nonneg (by norm_num) s.pos)
  have e := s.first (g.x (g.r x)) a
  rw [g.rx] at e
  have hi : Function.Injective g.y := Function.LeftInverse.injective g.cy
  exact (e.trans (s.first x a).symm).mono (s.four z (hi.ne (by decide : (0:J) ≠ 1)))

theorem copyR (y : Y) (b : I) :
    Square.Close (2*δ) (T * ((Q (g.y (g.c y))).post Prod.fst).P b)
      (T * ((Q y).post Prod.fst).P b) := by
  by_cases z : g.y (g.c y) = y
  · rw [z]
    exact (Square.Close.refl _).mono (mul_nonneg (by norm_num) s.pos)
  have e := s.last (g.y (g.c y)) b
  rw [g.cy] at e
  have hi : Function.Injective g.x := Function.LeftInverse.injective g.rx
  apply (e.symm.trans (s.last y b)).mono
  linarith only [s.four (hi.ne (by decide : (0:J) ≠ 1)) z]

theorem replace (x : X) (y : Y) (a b : I) :
    Square.Close (4*δ)
      (((s.links.snap (cover g)).p (g.r x)).P a * T * ((s.links.snap (cover g)).q (g.c y)).P b)
      (((P x).post Prod.fst).P a * T * ((Q y).post Prod.fst).P b) := by
  have hA := (s.copyL x a).rproj (((Q (g.y (g.c y))).post Prod.fst).proj b)
  have hB := (s.copyR y b).lproj (((P x).post Prod.fst).proj a)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc] at hB
  exact (hA.trans hB).mono (by linarith)

#print axioms four
#print axioms replace
end Rates
end
end MIPStar.Connes.Phase3Wing.Twill
