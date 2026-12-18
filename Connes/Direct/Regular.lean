module

public import Connes.Direct.Move

@[expose] public section
/-! Adapted from TerminalRegular §3. A single coefficient on the input energy is
preserved on pushing a contraction through the partial isometry. -/
namespace MIPStar.Connes.Direct

open Matrix ThomGame.Analysis
open Terminal (Profile Recovered Regular contract)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

variable {m n h : ℕ} {U : Fin h → UnitaryMatrix n} {W : Fin (h+h) → UnitaryMatrix m}
    {D : StarSubalgebra ℂ (CMatrix m)} {Z : Matrix (Fin m) (Fin n) ℂ}

variable {p : Profile} (hp : Admissible p)
include hp

theorem loss {P X : CMatrix n} (hP : IsStarProjection P)
    (hc : matrixTraceReal n (1-P) ≤ (1/2)^43+p.lost+p.rounding) (hx : matrixOpNorm X ≤ 1) :
    hsNorm (X - P*X*P) ≤ p.omitCost := by
  have ht : (normalizedTrace (1-P)).re ≤ (1/2)^43+p.lost+p.rounding := by
    simpa only [matrixTraceReal,normalizedTrace_re] using hc
  apply (matrixProjection_compression_loss _ _ hP hx).trans
  exact Real.sqrt_le_iff.mpr ⟨hp.omitCost,
    (mul_le_mul_of_nonneg_left ht (by norm_num)).trans hp.compression⟩

theorem push_root [NeZero h] (hs : Move.Small Z)
    (hi : matrixIntertwiningEnergy n (Fin.append U U) W Z ≤ p.move^2)
    {X : CMatrix n} (hx : matrixOpNorm X ≤ 1) :
    Real.sqrt (matrixIntertwiningEnergy n W W (Z*X*Zᴴ)) ≤
      Real.sqrt (Crown.cost U X) + 2*p.move := by
  have he := Twins.energy_sandwich n (Fin.append U U) W (contract hs) (show ‖X‖ ≤ 1 from hx)
  rw [Move.energy_double] at he
  exact he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_iff.mpr ⟨hp.move,hi⟩) (by norm_num)))

theorem pull_energy [NeZero h] (hD : Recovered (h := h) p n W D) {hd : Z*Zᴴ ∈ D}
    (hz : IsStarProjection (Zᴴ*Z))
    (hi : matrixIntertwiningEnergy n (Fin.append U U) W Z ≤ p.move^2)
    {X : CMatrix n} (hx : X ∈ Move.moved hd) (hn : matrixOpNorm X ≤ 1) :
    Real.sqrt (Crown.cost U X) ≤ p.energy := by
  obtain ⟨T,ht,htn,hsupp,hcost⟩ := Ease.supported hz hx hn U
  have hs := Move.small_pi hz
  have he := hD.energy _ (Move.push_mem ht) (hs.push htn)
  have h₂ := Twins.energy_sandwich n W (Fin.append U U) (contract hs.adj)
    (show ‖Z*T*Zᴴ‖ ≤ 1 from hs.push htn)
  rw [Move.energy_adj,conjTranspose_conjTranspose,Move.energy_double] at h₂
  have hc : Zᴴ * (Z*T*Zᴴ) * Z = T := by simpa only [Matrix.mul_assoc] using hsupp
  rw [hc] at h₂
  have h₃ := h₂.trans (add_le_add he (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_iff.mpr ⟨hp.move,hi⟩) (by norm_num)))
  rw [hcost,Real.sqrt_mul (by norm_num),show Real.sqrt 4 = 2 by norm_num]
  exact (mul_le_mul_of_nonneg_left h₃ (by norm_num)).trans hp.inclusion

theorem regular [NeZero h] (hD : Recovered (h := h) p n W D)
    (hz : IsStarProjection (Zᴴ*Z)) (hd : Z*Zᴴ ∈ D)
    (hi : matrixIntertwiningEnergy n (Fin.append U U) W Z ≤ p.move^2)
    (hc : matrixTraceReal n (1-Zᴴ*Z) ≤ (1/2)^43+p.lost+p.rounding) :
    Regular p U (Move.moved hd) := by
  have hs := Move.small_pi hz
  constructor
  · intro X hx
    obtain ⟨Y,hy,hyn,hyq⟩ := hD.distance _ (hs.push hx)
    have hb := hs.adj.push hyn
    rw [conjTranspose_conjTranspose] at hb
    refine ⟨Zᴴ*Y*Z,Move.pull_mem hd hy,hb,?_⟩
    apply (Crown.triangle _ ((Zᴴ*Z)*X*(Zᴴ*Z)) _).trans
    have h₁ := loss hp hz hc hx
    have h₂ := (Move.pull_distance hs X Y).trans hyq
    have h₃ := mul_le_mul_of_nonneg_left (push_root hp hs hi hx) hp.factor.le
    linarith only [h₁,h₂,h₃,hp.near]
  · intro X hx hn
    exact pull_energy hp hD hz hi hx hn

theorem transfer [NeZero n] [NeZero m] [NeZero h]
    (hD : Recovered (h := h) p n W D) (hy : IsStarProjection (Zᴴ*Z))
    (hc : matrixTraceReal n (1-Zᴴ*Z) ≤ p.lost)
    (hi : matrixIntertwiningEnergy n (Fin.append U U) W Z ≤ p.cut^2) :
    ∃ A, Regular p (fun j => Relax.pad n (U j)) A := by
  obtain ⟨Y,hz,hd,hj,ht⟩ := prepare hp U hD hy hc hi
  exact ⟨_,regular hp (scaled hp hD) hz hd hj ht⟩

end
end MIPStar.Connes.Direct
