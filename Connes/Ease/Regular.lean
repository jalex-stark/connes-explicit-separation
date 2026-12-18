module

public import Connes.Ease.Support

@[expose] public section
/-! FINITE2 §7. Only the uniform approximation test pays for the omitted
summand. Centering the moved algebra keeps the energy test independent of
the coverage deficit. -/
namespace MIPStar.Connes.Ease

open Matrix ThomGame.Analysis
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

variable {m n h : ℕ} {U : Fin h → UnitaryMatrix n} {W : Fin (h+h) → UnitaryMatrix m}
    {D : StarSubalgebra ℂ (CMatrix m)} {Z : Matrix (Fin m) (Fin n) ℂ}

/-- Uniform compression error on all contractions. -/
theorem loss {P X : CMatrix n} (hp : IsStarProjection P)
    (hc : matrixTraceReal n (1-P) ≤ (1/2)^51) (hx : matrixOpNorm X ≤ 1) :
    hsNorm (X - P*X*P) ≤ (1/2)^25 := by
  have ht : (normalizedTrace (1-P)).re ≤ (1/2)^51 := by
    simpa only [matrixTraceReal,normalizedTrace_re] using hc
  exact (matrixProjection_compression_loss _ _ hp hx).trans
    (Real.sqrt_le_iff.mpr ⟨by positivity,by linarith only [ht]⟩)

theorem push_root (hs : Move.Small Z)
    (hi : matrixIntertwiningEnergy n (Fin.append U U) W Z ≤ (1/2)^88)
    {X : CMatrix n} (hx : matrixOpNorm X ≤ 1) :
    Real.sqrt (matrixIntertwiningEnergy n W W (Z*X*Zᴴ)) ≤
    2 * Real.sqrt (Crown.cost U X) + (1/2)^42 := by
  have he := Move.energy_push n (Fin.append U U) W hs hx
  rw [Move.energy_double] at he
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  have h0 := Real.sqrt_nonneg (Crown.cost U X)
  have h1 := Real.sq_sqrt (Crown.cost_pos U X)
  linarith only [he,hi,h0,h1]

/-- An exactly supported contraction is recovered from its pushforward.
The resulting energy estimate has no term for missing rank. -/
theorem pull_energy (hD : Refine.Recovered (h := h) n W D) {hd : Z*Zᴴ ∈ D}
    (hz : IsStarProjection (Zᴴ*Z))
    (hi : matrixIntertwiningEnergy n (Fin.append U U) W Z ≤ (1/2)^88)
    {X : CMatrix n} (hx : X ∈ Move.moved hd) (hn : matrixOpNorm X ≤ 1) :
    Real.sqrt (Crown.cost U X) ≤ energyTol := by
  obtain ⟨T,ht,htn,hsupp,hcost⟩ := supported hz hx hn U
  have hs := Move.small_pi hz
  have he := hD.energy _ (Move.push_mem ht) (hs.push htn)
  have h₁ := pow_le_pow_left₀ (Real.sqrt_nonneg _) he 2
  rw [Real.sq_sqrt (matrixIntertwiningEnergy_nonneg _ _ _ _)] at h₁
  have h₂ := Move.energy_push n W (Fin.append U U) hs.adj (hs.push htn)
  rw [Move.energy_adj,conjTranspose_conjTranspose,Move.energy_double] at h₂
  have hc : Zᴴ * (Z*T*Zᴴ) * Z = T := by simpa only [Matrix.mul_assoc] using hsupp
  rw [hc] at h₂
  rw [hcost,energyTol]
  exact Real.sqrt_le_iff.mpr ⟨by positivity,by linarith only [h₁,h₂,hi]⟩

/-- Both regularity tests in the common padded dimension. -/
theorem regular (hD : Refine.Recovered (h := h) n W D)
    (hz : IsStarProjection (Zᴴ*Z)) (hd : Z*Zᴴ ∈ D)
    (hi : matrixIntertwiningEnergy n (Fin.append U U) W Z ≤ (1/2)^88)
    (hc : matrixTraceReal n (1-Zᴴ*Z) ≤ (1/2)^51) :
    Regular U (Move.moved hd) := by
  have hs := Move.small_pi hz
  constructor
  · intro X hx
    obtain ⟨Y,hy,hyn,hyq⟩ := hD.distance _ (hs.push hx)
    have hb := hs.adj.push hyn
    rw [conjTranspose_conjTranspose] at hb
    refine ⟨Zᴴ*Y*Z,Move.pull_mem hd hy,hb,?_⟩
    apply (Crown.triangle _ ((Zᴴ*Z)*X*(Zᴴ*Z)) _).trans
    have h₁ := loss hz hc hx
    have h₂ := (Move.pull_distance hs X Y).trans hyq
    have h₃ := push_root hs hi hx
    unfold distanceTol
    linarith only [h₁,h₂,h₃]
  · intro X hx hn
    exact pull_energy hD hz hi hx hn

#print axioms pull_energy
#print axioms regular

end
end MIPStar.Connes.Ease
