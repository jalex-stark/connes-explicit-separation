module

public import Connes.ATCutCost.Uniform
public import Connes.TallGap.Control
public import Connes.ThermalReady

@[expose] public section
/-!
For the linear map F−F², apply the uniform square-sum theorem directly
in Hilbert–Schmidt norm. On a self-adjoint contraction A, F(A) is a
contraction with energy at most β², so the distance hypothesis gives
257β. This avoids the large cost of separating the mixed energy and
movement estimate at the point F(A).
-/
namespace MIPStar.Connes.ATCutCost

open ThomGame.Analysis Gauge
open Refine (Channel)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ} {U : Fin h → UnitaryMatrix d} {β : ℝ}
variable {c : Channel U β} {X : CMatrix d}

def Contractive (c : Channel U β) : Prop :=
  ∀ X, matrixOpNorm (c.F X) ≤ matrixOpNorm X

noncomputable def error (c : Channel U β) : CMatrix d →ₗ[ℂ] CMatrix d :=
  c.F - c.F.comp c.F

theorem small (f : Pulse.Profile c) (h : Contractive c) : Small (error c) ((257*β)^2) := by
  intro X _ hn
  have he := f.sharp.distance (c.F X) ((h X).trans hn)
  rw [Thermal.coefficient] at he
  exact pow_le_pow_left₀ (hsNorm_nonneg _) (by
    change hsNorm (c.F X - c.F (c.F X)) ≤ 257*β
    linarith only [he,f.sharp.energy X hn]) 2

theorem error_family [NeZero d] (f : Pulse.Profile c) (h : Contractive c) :
    Charge.Family (fun X => 0 ≤ X) (fun X => hsNorm (error c X)^2) (2^18*β^2) := by
  refine ⟨le_rfl,fun _ h => h,fun _ _ h t => smul_nonneg t h,?_,?_⟩
  · intro X t
    rw [←Complex.coe_smul,map_smul,Complex.coe_smul,hsNorm_real_smul,mul_pow,sq_abs]
  · intro I inst X hx hs
    apply (uniform (small f h) X (fun i => (hx i).isSelfAdjoint) hs).trans
    linarith only [sq_nonneg β]

structure Control (c : Channel U β) extends TallGap.Tuned c where
  penalty : CMatrix d →ₗ[ℝ] ℝ
  penalty_pos : ∀ X, 0 ≤ X → 0 ≤ penalty X
  bound : penalty 1 ≤ 2^18*β^2
  idempotence : ∀ {X}, 0 ≤ X → hsNorm (c.F X-c.F (c.F X))^2 ≤ penalty (X*X)

theorem tuned [NeZero d] [NeZero h] (f : Pulse.Profile c) (h : Contractive c) (hb : 0 < β) :
    Nonempty (Control c) := by
  obtain ⟨p⟩ := TallGap.tuned f hb
  obtain ⟨A,ha,hm,he⟩ := Charge.separate (error_family f h) (by positivity)
  refine ⟨⟨p,fee A,fun X hx => (Complex.nonneg_iff.mp
    (normalizedTrace_mul_nonneg A X ha hx)).1,?_,fun {_} h => he _ h⟩⟩
  change (normalizedTrace (A*1)).re ≤ _
  rwa [mul_one]

end MIPStar.Connes.ATCutCost
