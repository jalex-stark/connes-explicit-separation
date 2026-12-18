module

public import Connes.TallGap.Estimate
public import Connes.FoldBack.Plain
public import Connes.Cooling.Loss
public import Connes.Ramp.Round
public import Connes.Climb.Parameters
public import Connes.HalfStack.Stage
public import Connes.Radius.Coverage
public import Connes.Ramp.Stage
public import Connes.Refine.Interface
public import Connes.FineCut.Schedule
public import Connes.FineCut.Coarea
public import Connes.GyzInterface
public import Connes.SmoothCover.Family
public import Connes.Cover.Coverage
public import Connes.Resolve.Inverse
public import Connes.Refine.Variance
public import Connes.Refine.Round
public import Connes.FaceTest.Distance
public import Connes.Gauge.Bills

@[expose] public section
/-! Keep the original linear charges for near-idempotence and
smoothed energy, but use the stronger signed estimate for movement. -/
namespace MIPStar.Connes.TallGap

open ThomGame.Analysis Gauge
open Refine (Channel)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n j : ℕ} {U : Fin h → UnitaryMatrix d} {β γ ν a e : ℝ}
variable {c : Channel U β} {X : CMatrix d} {s : Aperture.Seed c n γ ν}

structure Tuned (c : Channel U β) where
  w : Control c
  q : CMatrix d →ₗ[ℝ] ℝ
  pos : ∀ X, 0 ≤ X → 0 ≤ q X
  mass : q 1 ≤ 2^41*β^2
  sharp : ∀ X, 0 ≤ X → hsNorm (X-c.F X)^2 ≤
    73728 * matrixCoordinateEnergy U X + (1/2:ℝ)^32 * hsNorm X^2 + q (X*X)

theorem tuned [NeZero d] [NeZero h] (f : Pulse.Profile c) (hb : 0 < β) :
    Nonempty (Tuned c) := by
  obtain ⟨w⟩ := Gauge.cost c hb
  obtain ⟨A,ha,hm,he⟩ := Charge.separate (error_family f) (by positivity)
  refine ⟨⟨w,fee A,fun X hx => (Complex.nonneg_iff.mp
    (normalizedTrace_mul_nonneg A X ha hx)).1,?_,?_⟩⟩
  · change (normalizedTrace (A*1)).re ≤ _
    rwa [mul_one]
  intro X hx
  have hh := he X hx
  unfold error at hh
  change _ ≤ _ + (normalizedTrace (A*(X*X))).re
  linarith only [hh]

variable (p : Tuned c) (r : HalfStack.Stage s j a e)

noncomputable def travel : CMatrix d →ₗ[ℝ] ℝ :=
  p.q + (2^17:ℝ) • p.w.penalty

theorem travel_apply (X : CMatrix d) : travel p X = p.q X + 2^17*p.w.penalty X := rfl

theorem travel_pos (X : CMatrix d) (hx : 0 ≤ X) : 0 ≤ travel p X :=
  add_nonneg (p.pos X hx) (mul_nonneg (by norm_num) (p.w.penalty_pos X hx))

theorem travel_mass : travel p 1 ≤ 2^57*β^2 := by
  rw [travel_apply]
  linarith only [p.mass,p.w.penalty_mass,sq_nonneg β]

theorem variance [NeZero d] (hx : 0 ≤ X) :
    c.variance X ≤ 73728 * matrixCoordinateEnergy U X +
      (1/64000:ℝ)*hsNorm X^2 + travel p (X*X) := by
  rw [travel_apply]
  linarith only [c.variance_le hx,p.sharp X hx,p.w.idempotence hx,
    sq_nonneg (hsNorm X - 2^17*hsNorm (c.F X-c.F (c.F X))),sq_nonneg (hsNorm X)]

theorem drift (hx : 0 ≤ X) :
    Ramp.defect c X ^ 2 ≤ (1/2:ℝ)^34 * hsNorm X^2 + p.w.drift (X*X) := by
  have ht := c.symm_pos hx
  have hk := (reverse c).kadison ht.isSelfAdjoint
  have hu := (symmetric c).kadison hx.isSelfAdjoint
  have hT := c.pos' _ (sub_nonneg.mpr hu)
  rw [map_sub,sub_nonneg] at hT
  have hh := p.w.idempotence (c.pos' _ ht)
  have hn := ((reverse c).hs ht.isSelfAdjoint).trans ((symmetric c).hs hx.isSelfAdjoint)
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (hsNorm_nonneg _) hn 2) (by norm_num))
    (Gauge.mono p.w.penalty_pos (hk.trans hT)))

theorem probe (i : Fin n) (hx : 0 ≤ X) :
    matrixCoordinateEnergy U (c.symm (r.back i X)) ≤ p.w.probe (r.back i (X*X)) := by
  have hY := r.positive i hx
  have ht := p.w.energy _ (c.pos' _ hY)
  have hk := (reverse c).kadison hY.isSelfAdjoint
  exact (ht.trans (Gauge.mono p.w.posD hk)).trans
    (Gauge.mono (D:=p.w.probe) p.w.probe_pos (FoldBack.back_square r i hx))

end MIPStar.Connes.TallGap
