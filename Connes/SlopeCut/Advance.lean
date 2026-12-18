module

public import Connes.SlopeCut.Path
public import Connes.SlopeCut.Matrix

@[expose] public section
/-! The sum of widths controls growth through the adjoint relation. -/
namespace MIPStar.Connes.SlopeCut
open ThomGame.Analysis Ramp
open HighStart (Stage)
open OnePull (propagate)
open Refine (Channel)
open Aperture (Seed)
open Climb (imageBound row)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n j : ℕ} [NeZero d] [NeZero h] {U : Fin h → UnitaryMatrix d}
variable {β M e m u γ ν ρ C a : ℝ} {c : Channel U β} {s : Seed c n γ 3}

theorem advance (f : Pulse.Profile c) (r : Stage s j M e C) (hg : 0 < γ)
    (z : Step γ β e m u a) (hs : 1 ≤ (1-2*(M+m))*growth 7) :
    Nonempty (Stage s (j+1) (M+m) u (C+a)) := by
  have edge : 0 < 1-2*m := by linarith only [z.edge]
  have hr : 0 < row γ := by unfold row; positivity
  have hsum := r.row hg
  have hG := Moment.effects c r.P (fun i => (r.proj i).nonneg)
    (fun i => (r.proj i).le_one) hr hsum
  have ht := Pulse.estimate f r.P r.proj hr hsum r.energy
  let Y := fun i => c.F (r.P i)
  have hv (i : Fin n) : 0 ≤ Y i := c.pos _ (r.proj i).nonneg
  have hy (i : Fin n) : Y i ≤ 1 := Pulse.map_le c (r.proj i).le_one
  have hu : (∑ i, matrixCoordinateEnergy U (Y i)) + ∑ i, Pulse.variance (Y i)/2 ≤
      Pulse.activeBudget e (imageBound γ β) (row γ*β) := by
    unfold Pulse.activeBudget at ht ⊢
    unfold Y imageBound
    linarith only [ht,hG]
  have hz := Finset.sum_nonneg (s:=Finset.univ)
    (fun i _ => matrixCoordinateEnergy_nonneg U (Y i))
  have hb : 0 ≤ Pulse.activeBudget e (imageBound γ β) (row γ*β) :=
    (add_nonneg hz (Finset.sum_nonneg fun i _ =>
      div_nonneg (Pulse.variance_nonneg (hv i) (hy i)) (by norm_num))).trans hu
  obtain ⟨t,hint,hE⟩ := choose_cut Y (fun i => (hv i).isSelfAdjoint.isHermitian)
    hv hy U z.pos z.edge z.next ((mul_le_mul hu hG hz hb).trans z.spectral)
  let Q := fun i => matrixSpectralCut (Y i) t
  have hp (i : Fin n) : IsStarProjection (Q i) :=
    matrixSpectralCut_isStarProjection (hv i).isSelfAdjoint.isHermitian _
  have high (i : Fin n) : (1-2*m) • Q i ≤ c.F (r.P i) :=
    (smul_le_smul_of_nonneg_right hint.1 (hp i).nonneg).trans
      (Refine.cut_scale (hv i) (edge.trans_le hint.1))
  refine ⟨Q,hp,hE,?_,add_nonneg r.nonneg z.pos.le,hs,fun i =>
    propagate (hp i) r.nonneg r.edge.le z.pos.le (r.propagated i) (high i)⟩
  have hm : 0 < m/8 := div_pos z.pos (by norm_num)
  refine (Cooling.common c r.P r.proj hm hint.2).trans (add_le_add r.coverage ?_)
  rw [inv_mul_le_iff₀ hm]
  rw [← Finset.sum_div] at hu
  unfold Y at hu hz
  linarith only [hu,hz,z.coverage]

end MIPStar.Connes.SlopeCut
