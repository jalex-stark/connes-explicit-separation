module

public import Connes.BroadClip.Step

@[expose] public section
/-! Spend the guard in the last step. The output is supported on
the prescribed spectral subspace independently of the number and
widths of all the intermediate broad cuts. -/
namespace MIPStar.Connes.BroadClip
open ThomGame.Analysis Refine
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

def peak (A r β : ℝ) := 5*A+5*scale r β
def remaining (K A r β e L : ℝ) := price r β e + spill K A L

structure Last (β K A r e C L y C' : ℝ) (v : ℝ) : Prop where
  pos : 0 < r
  out : 0 ≤ y
  gentle : 0 < v
  coverage : C + (v*r + ((v+1)/v)*spill K A L) + 32*remaining K A r β e L ≤ C'
  energy : 5*(peak A r β + remaining K A r β e L)*peak A r β ≤ y^2

variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d} {β A K r e C L a b k v y C' : ℝ}
  {c : Channel U β} {Z : Fin n → CMatrix d}

structure Window (U : Fin h → UnitaryMatrix d) (Z : Fin n → CMatrix d) (a b k A : ℝ) : Prop where
  pos : ∀ i, 0 ≤ Z i
  small : 0 < a
  rate : 0 ≤ k
  slope : 3/2 ≤ k*(b-a)
  energy : k^2 * (∑ i, matrixCoordinateEnergy U (Z i)) ≤ A

def wall (Z : Fin n → CMatrix d) (b k : ℝ) := fun i => lower (Z i) b k

theorem guard (f : Pulse.Profile c) (g : PairBound c K) (hK : 0 ≤ K)
    (w : Window U Z a b k A) : Guard c (wall Z b k) K A := by
  refine ⟨f,g,hK,fun i => (window_positive (w.pos i) a b k).2.2.1,?_⟩
  have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    (window_energy U (w.pos i) w.rate a b).2
  rw [←Finset.mul_sum] at h
  exact h.trans w.energy

variable [NeZero d] [NeZero h] (g : Guard c (wall Z b k) K A)
    (w : Window U Z a b k A) (u : Batch U (wall Z b k) r e C L)

def lastImage (c : Channel U β) (a : ℝ) (u : Batch U (wall Z b k) r e C L) :=
  fun i => pressed (Z i) a k (image c u i)

include g w in
theorem last_energy (hr : 0 < r) :
    (∑ i, matrixCoordinateEnergy U (lastImage c a u i)) ≤ peak A r β := by
  have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    press_energy U (window_positive (w.pos i) a b k).1 (window_positive (w.pos i) a b k).2.1
      (c.pos _ (u.proj i).nonneg) (Pulse.map_le c (u.proj i).le_one)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at h
  have h' := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    (window_energy U (w.pos i) w.rate a b).1
  rw [←Finset.mul_sum] at h'
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (h'.trans w.energy) (by norm_num))
    (mul_le_mul_of_nonneg_left (prices u g.profile hr).1 (by norm_num)))

include g w in
theorem last_variance (hr : 0 < r) :
    (∑ i, Pulse.variance (lastImage c a u i) / 2) ≤ remaining K A r β e L := by
  have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    window_leak (window_positive (w.pos i) a b k).1 (window_positive (w.pos i) a b k).2.1
      (c.pos _ (u.proj i).nonneg) (Pulse.map_le c (u.proj i).le_one) (window_bound (w.pos i) w.slope)
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at h
  have h' := (prices u g.profile hr).2.1
  have hl := family_shift u g
  rw [←Finset.sum_div] at h' ⊢
  unfold wall image at hl
  unfold image at h'
  unfold remaining lastImage pressed image
  linarith only [h,h',hl]

include g w u in
theorem press (s : Last β K A r e C L y C' v) :
    ∃ Q : Fin n → CMatrix d, (∀ i, IsStarProjection (Q i)) ∧
      (∑ i, matrixCoordinateEnergy U (Q i)) ≤ y ∧ deficit Q ≤ C' ∧
      ∀ i, a • Q i ≤ Z i := by
  let X := lastImage c a u
  have hp (i : Fin n) : 0 ≤ image c u i := c.pos _ (u.proj i).nonneg
  have hu (i : Fin n) : image c u i ≤ 1 := Pulse.map_le c (u.proj i).le_one
  have hx (i : Fin n) : 0 ≤ X i := pressed_pos (w.pos i) (hp i) a k
  have hy (i : Fin n) : X i ≤ 1 := (pressed_le (w.pos i) w.rate (hu i) a).trans
    (matrixSpectralCut_isStarProjection (w.pos i).isSelfAdjoint.isHermitian _).le_one
  have he := last_energy g w u s.pos
  have hv := last_variance g w u s.pos
  obtain ⟨t,ht,h⟩ := threshold X hx hy U s.out he (add_le_add he hv)
    (a:=1/16) (by norm_num) (by norm_num) (by norm_num : (0:ℝ) ≤ 5)
    (by norm_num [curve]) s.energy
  refine ⟨fun i => matrixSpectralCut (X i) t,fun i =>
    matrixSpectralCut_isStarProjection (hx i).isSelfAdjoint.isHermitian t,h,?_,fun i =>
      pressed_cut (w.pos i) w.rate (hp i) (hu i) w.small
        (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/16) ht.1)⟩
  have hl : deficit (image c u) ≤ C :=
    (transport c u.P fun i => (u.proj i).nonneg).trans u.coverage
  have hc := expense Z (image c u) w.pos hp s.gentle (row_image c u.row) w.slope
  have hd : deficit X ≤ C+(v*r + ((v+1)/v)*spill K A L) :=
    hc.trans (add_le_add hl (add_le_add le_rfl (mul_le_mul_of_nonneg_left (family_shift u g)
      (div_nonneg (add_nonneg s.gentle.le zero_le_one) s.gentle.le))))
  refine (cut X hx hy (m:=1/16) (by norm_num)
    (by linarith only [ht.2])).trans ((add_le_add hd ?_).trans s.coverage)
  rw [← Finset.sum_div] at hv
  unfold X
  linarith only [hv]

end
end MIPStar.Connes.BroadClip
