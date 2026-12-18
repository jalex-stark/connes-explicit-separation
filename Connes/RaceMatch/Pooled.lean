import Connes.MatrixSupport.Clamp
import Connes.RaceMatch.Mixing
import Connes.CapPrice.Pooled
import Connes.CapPrice.Sample

/-!
# Pooled test at shorter times

Adapt OneMatch.PriceBound and Pool. The corrected tuple costs 512
on the input energy root, so the same absorption works at n ≥ 2³⁰. The sharper samples support a 4/5 polarization.
-/
namespace MIPStar.Connes.RaceMatch
open MIPStar.Connes.MatrixSupport

open Matrix AltPort Crown Terminal Finset
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m h : ℕ} {W : Fin h → UnitaryMatrix m} {n : ℕ}
    {A B X Y V : CMatrix m} {δ b g : ℝ} {w : Window}

open QuickMatch (Control)
open CapPrice (Sample dual limit)
open Lines (heat_real form_bounds form_pos)
open OneMatch ( energy_sum clip_left clip_right clip_op)
variable [NeZero m] [NeZero h] {D : CMatrix m} {s : ℝ}

omit [NeZero h] in
theorem move_bound (hn : (2:ℝ)^30 ≤ n) (hd : hsNorm D^2 ≤ s/2)
    (he : (n:ℝ)*matrixCoordinateEnergy W X ≤ 4*s)
    (hy : hsNorm (X-Y) ≤ 512*Real.sqrt (matrixCoordinateEnergy W X) + b) :
    (metric m).dot D (X-Y) ≤ 1/32*s + 16*b^2 := by
  refine ((dot_cs _ _).trans (mul_le_mul_of_nonneg_left hy (hsNorm_nonneg _))).trans ?_
  have hh := (mul_le_mul_of_nonneg_right hn (matrixCoordinateEnergy_nonneg W X)).trans he
  have hl := sq_nonneg (hsNorm D - 2^13 * Real.sqrt (matrixCoordinateEnergy W X))
  rw [sub_sq,mul_pow,Real.sq_sqrt (matrixCoordinateEnergy_nonneg W X)] at hl
  linarith only [hd,hh,hl,sq_nonneg (hsNorm D-32*b),sq_nonneg (hsNorm D)]

theorem test {w : Window} (hw : Works w g) (ht : Control w W)
    (hx : matrixOpNorm X ≤ 1) (he : (w.steps:ℝ)*matrixCoordinateEnergy W X ≤ 4*s)
    (hs : (metric m).dot V D = s) (hd : V - heat W w.steps V = D)
    (hb : hsNorm D^2 ≤ s/2) (hp : 5/6*s ≤ (metric m).dot D X) :
    s ≤ limit w := by
  obtain ⟨Y,_,hy,he'⟩ := ht X hx
  have hn : (2:ℝ)^30 ≤ w.steps := by
    rw [Window.steps_cast]
    exact pow_le_pow_right₀ (by norm_num) (by have := hw.long; omega)
  have hl := move_bound hn hb he hy
  rw [Form.sub'] at hl
  unfold limit
  linarith only [hl,hp,dual hd hs he',hb,sq_nonneg (hsNorm D),
    sq_nonneg w.buffer,mul_nonneg (Nat.cast_nonneg (α:=ℝ) w.steps) (sq_nonneg w.root)]

variable {I : Type*} [Fintype I]

theorem pool {w : Window} (hw : Works w g) (ht : Control w W)
    (A B V : I → CMatrix m) (u : I → ℝ)
    (ha : ∀ i, IsStarProjection (A i)) (hb : ∀ i, IsStarProjection (B i))
    (hl : Pairwise fun i j => A i * A j = 0) (hr : Pairwise fun i j => B i * B j = 0)
    (hc : ∀ i j, Commute (A i) (W j).val)
    (h : ∀ i, Sample W w.steps (u i) (A i) (B i) (V i)) :
    (∑ i, u i * hsNorm (V i)^2) ≤ limit w := by
  classical
  let D := fun i => u i • V i
  let X := fun i => matrixRectClamp (V i)
  have hd (i) : A i * D i = D i := by unfold D; rw [Matrix.mul_smul,(h i).left]
  have hx (i) : A i * X i = X i := clip_left (h i).left
  have hh := matrixOrthogonalRectangles_sum_contraction A B X ha hb hl hr hx
    (fun i => clip_right (h i).right) (fun _ => clip_op _)
  refine test hw ht (D:=∑ i, D i) (V:=∑ i, V i) hh ?_ ?_ ?_ ?_ ?_
  · rw [energy_sum A X ha hl hx hc,Finset.mul_sum,Finset.mul_sum]
    exact sum_le_sum fun i _ => (h i).energy
  · rw [Lines.orthogonal_sum A V D ha hl (fun i => (h i).left) hd]
    simp only [D,Form.scale',metric_self]
  · rw [map_sum,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => (h i).law
  · rw [matrixOrthogonalRectangles_sum_hsNorm_sq A D ha hl hd]
    rw [Finset.sum_div]
    exact sum_le_sum fun i _ => (h i).small
  · rw [Lines.orthogonal_sum A D X ha hl hd hx,Finset.mul_sum]
    exact sum_le_sum fun i _ => (h i).weighted

end
end MIPStar.Connes.RaceMatch
