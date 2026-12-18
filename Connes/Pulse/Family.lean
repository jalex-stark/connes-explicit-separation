module

public import Connes.Pulse.Distance
public import Connes.Pulse.Coarea
public import Connes.Moment.Channel

/-! Numerics to use the same coarea statement both locally and
across a family with a joint threshold. -/

@[expose] public section
namespace MIPStar.Connes.Pulse

open ThomGame.Analysis
open Refine (Channel)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ} [NeZero d] [NeZero h] {U : Fin h → UnitaryMatrix d} {β : ℝ}
variable {c : Channel U β} {ι : Type*} [Fintype ι] [DecidableEq ι] {r e : ℝ}

noncomputable def activeBudget (e G k : ℝ) := 2^16*e + 6*k^2 + 2^36*G

omit [NeZero h] in
theorem estimate (a : Profile c) (P : ι → CMatrix d) (hp : ∀ i, IsStarProjection (P i))
    (hr : 0 < r) (hs : (∑ i, P i) ≤ r • (1 : CMatrix d))
    (he : (∑ i, matrixCoordinateEnergy U (P i)) ≤ e) :
    (∑ i, matrixCoordinateEnergy U (c.F (P i))) + (∑ i, variance (c.F (P i)) / 2) ≤
      activeBudget e (∑ i, matrixCoordinateEnergy U (c.F (P i))) (r*β) := by
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => profile a (hp i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at hh
  have hd := scaled a P (fun i => (hp i).nonneg) hr hs
  rw [← Finset.sum_div,activeBudget]
  linarith only [hh,hd,he,sq_nonneg (r*β),
    Finset.sum_nonneg (s := Finset.univ) (fun i _ => matrixCoordinateEnergy_nonneg U (P i)),
    Finset.sum_nonneg (s := Finset.univ) (fun i _ => matrixCoordinateEnergy_nonneg U (c.F (P i)))]

theorem choose (a : Profile c) (P : ι → CMatrix d) (hp : ∀ i, IsStarProjection (P i))
    (hr : 0 < r) (hs : (∑ i, P i) ≤ r • (1 : CMatrix d))
    (he : (∑ i, matrixCoordinateEnergy U (P i)) ≤ e)
    {m s t w : ℝ} (hm : 0 < m) (hl : 1/2 ≤ s) (hu : t ≤ 1-m) (hi : s < t)
    (hw : 0 ≤ w)
    (hb : activeBudget e (r*(16/5*β^2)) (r*β) / m * (r*(16/5*β^2)) ≤ (w*(t-s))^2) :
    ∃ z ∈ Set.Icc s t,
      (∑ i, matrixCoordinateEnergy U (matrixSpectralCut (c.F (P i)) z)) ≤ w := by
  have hy (i : ι) := c.pos _ (hp i).nonneg
  have ho (i : ι) := map_le c (hp i).le_one
  obtain ⟨z,hz,h⟩ := choose_cut (fun i => c.F (P i))
    (fun i => (hy i).isSelfAdjoint.isHermitian) hy ho U hm hl hu hi
  refine ⟨z,hz,h.trans ((div_le_iff₀ (sub_pos.mpr hi)).mpr ?_)⟩
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg hw (sub_nonneg.mpr hi.le), ?_⟩
  have hG := Moment.effects c P (fun i => (hp i).nonneg) (fun i => (hp i).le_one) hr hs
  have hx := estimate a P hp hr hs he
  have hz' := Finset.sum_nonneg (s := Finset.univ)
    (fun i _ => matrixCoordinateEnergy_nonneg U (P i))
  have he' := hz'.trans he
  refine le_trans ?_ hb
  refine mul_le_mul (div_le_div_of_nonneg_right ?_ hm.le) hG
    (Finset.sum_nonneg fun i _ => matrixCoordinateEnergy_nonneg _ _) ?_
  · unfold activeBudget at hx ⊢
    linarith only [hx,hG]
  unfold activeBudget
  positivity

end MIPStar.Connes.Pulse
