module

public import Connes.Move.Algebra
public import Connes.Move.Energy
public import Connes.GyzInterface

@[expose] public section
/-! FINITE2.md §7. The two regularity inequalities follow by compression and
energy estimates for the completed partial isometry. All traces now have the
same denominator n. -/
namespace MIPStar.Connes.Move

open Matrix ThomGame.Analysis
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

variable {m n h : ℕ} {U : Fin h → UnitaryMatrix n} {W : Fin (h+h) → UnitaryMatrix m}
    {D : StarSubalgebra ℂ (CMatrix m)} {Z : Matrix (Fin m) (Fin n) ℂ}

/-- Uniform compression error on all contractions. -/
theorem loss {P X : CMatrix n} (hp : IsStarProjection P)
    (hc : matrixTraceReal n (1-P) ≤ (1/2)^118) (hx : matrixOpNorm X ≤ 1) :
    hsNorm (X - P*X*P) ≤ (1/2)^58 := by
  have ht : (normalizedTrace (1-P)).re ≤ (1/2)^118 := by
    simpa only [matrixTraceReal,normalizedTrace_re] using hc
  exact (matrixProjection_compression_loss _ _ hp hx).trans
    (Real.sqrt_le_iff.mpr ⟨by positivity,by linarith only [ht]⟩)

theorem pull_distance (hs : Small Z) (X : CMatrix n) (Y : CMatrix m) :
    hsNorm ((Zᴴ*Z)*X*(Zᴴ*Z) - Zᴴ*Y*Z) ≤ rectHSNorm n (Z*X*Zᴴ - Y) := by
  have ht := hs.adj.shrink n (Z*X*Zᴴ - Y)
  rw [rectHSNorm_eq_hsNorm,conjTranspose_conjTranspose,Matrix.mul_sub,Matrix.sub_mul] at ht
  simpa only [Matrix.mul_assoc] using ht

theorem push_root (hs : Small Z)
    (hi : matrixIntertwiningEnergy n (Fin.append U U) W Z ≤ (1/2)^224)
    {X : CMatrix n} (hx : matrixOpNorm X ≤ 1) :
    Real.sqrt (matrixIntertwiningEnergy n W W (Z*X*Zᴴ)) ≤
    2 * Real.sqrt (Crown.cost U X) + (1/2)^110 := by
  have he := energy_push n (Fin.append U U) W hs hx
  rw [energy_double] at he
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  have h0 := Real.sqrt_nonneg (Crown.cost U X)
  have h1 := Real.sq_sqrt (Crown.cost_pos U X)
  linarith only [he,hi,h0,h1]

theorem pull_energy [NeZero h] (hs : Small Z)
    (hi : matrixIntertwiningEnergy n (Fin.append U U) W Z ≤ (1/2)^224)
    {X : CMatrix n} (hx : matrixOpNorm X ≤ 1)
    (hc : hsNorm (X - (Zᴴ*Z)*X*(Zᴴ*Z)) ≤ (1/2)^58)
    (he : Real.sqrt (matrixIntertwiningEnergy n W W (Z*X*Zᴴ)) ≤ (1/2)^116) :
    Real.sqrt (Crown.cost U X) ≤ Crown.tol := by
  have h₁ := pow_le_pow_left₀ (Real.sqrt_nonneg _) he 2
  rw [Real.sq_sqrt (matrixIntertwiningEnergy_nonneg _ _ _ _)] at h₁
  have h₂ := energy_push n W (Fin.append U U) hs.adj (hs.push hx)
  rw [energy_adj,conjTranspose_conjTranspose,energy_double] at h₂
  have hc' : Zᴴ * (Z*X*Zᴴ) * Z = (Zᴴ*Z)*X*(Zᴴ*Z) := by simp only [Matrix.mul_assoc]
  rw [hc'] at h₂
  have h₃ := matrixIntertwiningEnergy_perturb_le n (Fin.append U U) (Fin.append U U)
    X ((Zᴴ*Z)*X*(Zᴴ*Z))
  rw [energy_double,energy_double,rectHSNorm_eq_hsNorm] at h₃
  have h₄ := pow_le_pow_left₀ (hsNorm_nonneg _) hc 2
  unfold Crown.tol
  exact Real.sqrt_le_iff.mpr ⟨by positivity,by linarith only [h₁,h₂,h₃,h₄,hi]⟩

/-- Move a recovered algebra back through a nearly full partial isometry
with final projection belonging to it. -/
theorem Recovered.regular [NeZero h] (hD : Recovered (h := h) n W D)
    (hz : IsStarProjection (Zᴴ*Z)) (hd : Z*Zᴴ ∈ D)
    (hi : matrixIntertwiningEnergy n (Fin.append U U) W Z ≤ (1/2)^224)
    (hc : matrixTraceReal n (1-Zᴴ*Z) ≤ (1/2)^118) :
    Crown.Regular U (moved hd) := by
  have hs := small_pi hz
  constructor
  · intro X hx
    obtain ⟨Y,hy,hyn,hyq⟩ := hD.distance _ (hs.push hx)
    have hb := hs.adj.push hyn
    rw [conjTranspose_conjTranspose] at hb
    refine ⟨Zᴴ*Y*Z,pull_mem hd hy,hb,?_⟩
    apply (Crown.triangle _ ((Zᴴ*Z)*X*(Zᴴ*Z)) _).trans
    have h₁ := loss hz hc hx
    have h₂ := (pull_distance hs X Y).trans hyq
    have h₃ := push_root hs hi hx
    unfold Crown.tol
    linarith only [h₁,h₂,h₃]
  · intro X hx hn
    exact pull_energy hs hi hn (loss hz hc hn) (hD.energy _ (push_mem hx) (hs.push hn))

#print axioms Recovered.regular

end
end MIPStar.Connes.Move
