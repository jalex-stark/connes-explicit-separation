module

public import Connes.ATCutPad.Config
public import Connes.LiftCut.Project

@[expose] public section
/-!
# Transport a regular algebra under a combined error budget

Adapt Spare.Regular to charge the sum of the actual energy root
of Y and the displacement of Z from L Y. No separate cut parameter
is needed in this statement.
-/
namespace MIPStar.Connes.ATCutPad

open Spare (Recovered perturb root_shift)

open Matrix ThomGame.Analysis Crown Terminal
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m n h : ℕ} {U : Fin h → UnitaryMatrix n} {W : Fin (h+h) → UnitaryMatrix m}
    {p : Profile} (hp : Admissible p) (H : Recovered p n W)
    {Y : Matrix (Fin m) (Fin n) ℂ} {Z : Matrix (Fin H.N) (Fin n) ℂ}

include hp

theorem loss {P X : CMatrix n} (hP : IsStarProjection P)
    (hc : matrixTraceReal n (1-P) ≤ (1/2)^28+p.lost+p.rounding) (hx : matrixOpNorm X ≤ 1) :
    hsNorm (X - P*X*P) ≤ p.omitCost := by
  have ht : (normalizedTrace (1-P)).re ≤ (1/2)^28+p.lost+p.rounding := by
    simpa only [matrixTraceReal,normalizedTrace_re] using hc
  apply (matrixProjection_compression_loss _ _ hP hx).trans
  exact Real.sqrt_le_iff.mpr ⟨hp.omitCost,
    (mul_le_mul_of_nonneg_left ht (by norm_num)).trans hp.compression⟩

theorem near [NeZero h] (hf : 2 ≤ p.factor)
    (hy : Move.Small Y) (hz : IsStarProjection (Zᴴ*Z)) (hd : Z*Zᴴ ∈ H.D)
    (hc : matrixTraceReal n (1-Zᴴ*Z) ≤ (1/2)^28+p.lost+p.rounding)
    (hj : Real.sqrt (matrixIntertwiningEnergy n (Fin.append U U) W Y) +
      rectHSNorm n (Z-H.L*Y) ≤ p.move)
    {X : CMatrix n} (hx : matrixOpNorm X ≤ 1) :
    ∃ A ∈ Move.moved hd, matrixOpNorm A ≤ 1 ∧
      hsNorm (X-A) ≤ p.factor*Real.sqrt (cost U X) + p.distance := by
  have hs := Move.small_pi hz
  obtain ⟨A,ha,han,haq⟩ := H.distance _ (hy.push hx)
  have hb := hs.adj.push han
  rw [conjTranspose_conjTranspose] at hb
  refine ⟨Zᴴ*A*Z,Move.pull_mem hd ha,hb,?_⟩
  apply (Crown.triangle _ ((Zᴴ*Z)*X*(Zᴴ*Z)) _).trans
  have h₁ := loss hp hz hc hx
  have h₂ := Move.pull_distance hs X A
  have he₀ := Twins.energy_sandwich n (Fin.append U U) W (contract hy) (show ‖X‖ ≤ 1 from hx)
  rw [Move.energy_double] at he₀
  have h₃ := mul_le_mul_of_nonneg_left he₀ hp.factor.le
  have h₄ := perturb n hs (H.small.mul hy) hx
  have he : H.L * (Y * X * Yᴴ) * H.Lᴴ = H.L * Y * X * (H.L * Y)ᴴ := by
    simp only [conjTranspose_mul,Matrix.mul_assoc]
  rw [he] at haq
  have h₅ := (Spare.triangle _ _ _ _).trans (add_le_add h₄ haq)
  have h₆ := mul_le_mul_of_nonneg_left hj hp.factor.le
  have h₇ := mul_le_mul_of_nonneg_right hf (rectHSNorm_nonneg n (Z-H.L*Y))
  linarith only [h₁,h₂,h₃,h₅,h₆,h₇,rectHSNorm_nonneg n (Z-H.L*Y),hp.near]

theorem pull_energy [NeZero n] [NeZero h] (hy : Move.Small Y)
    (hz : IsStarProjection (Zᴴ*Z)) {hd : Z*Zᴴ ∈ H.D}
    (hj : Real.sqrt (matrixIntertwiningEnergy n (Fin.append U U) W Y) +
      rectHSNorm n (Z-H.L*Y) ≤ p.move)
    {X : CMatrix n} (hx : X ∈ Move.moved hd) (hn : matrixOpNorm X ≤ 1) :
    Real.sqrt (cost U X) ≤ p.energy := by
  obtain ⟨T,ht,htn,hsupp,hcost⟩ := Ease.supported hz hx hn U
  have hs := Move.small_pi hz
  let A := Z*T*Zᴴ
  have ha : matrixOpNorm A ≤ 1 := hs.push htn
  have hb : matrixOpNorm (H.Lᴴ*A*H.L) ≤ 1 :=
    ((H.small.adj.mul (Move.small_op ha)).mul H.small).op
  have he := H.energy _ (Move.push_mem ht) ha
  have h₂ := Twins.energy_sandwich n W (Fin.append U U) (contract hy.adj)
    (show ‖H.Lᴴ*A*H.L‖ ≤ 1 from hb)
  rw [Move.energy_adj,conjTranspose_conjTranspose,Move.energy_double] at h₂
  have h₃ := h₂.trans (add_le_add he le_rfl)
  have hc : Zᴴ*A*Z = T := by simpa only [A,Matrix.mul_assoc] using hsupp
  have hf : (H.L*Y)ᴴ*A*(H.L*Y) = Yᴴ*(H.Lᴴ*A*H.L)*Y := by
    simp only [conjTranspose_mul,Matrix.mul_assoc]
  have h₄ := perturb n hs.adj (H.small.mul hy).adj ha
  rw [conjTranspose_conjTranspose,conjTranspose_conjTranspose,hc,hf,
    rectHSNorm_eq_hsNorm,←conjTranspose_sub,rectHSNorm_conjTranspose] at h₄
  have h₅ := (root_shift U T _).trans (add_le_add h₃ h₄)
  rw [hcost,Real.sqrt_mul (by norm_num),show Real.sqrt 4 = 2 by norm_num]
  linarith only [h₅,hj,hp.inclusion]

theorem regular [NeZero n] [NeZero h] (hf : 2 ≤ p.factor)
    (hy : Move.Small Y) (hz : IsStarProjection (Zᴴ*Z)) (hd : Z*Zᴴ ∈ H.D)
    (hc : matrixTraceReal n (1-Zᴴ*Z) ≤ (1/2)^28+p.lost+p.rounding)
    (hj : Real.sqrt (matrixIntertwiningEnergy n (Fin.append U U) W Y) +
      rectHSNorm n (Z-H.L*Y) ≤ p.move) :
    Regular p U (Move.moved hd) :=
  ⟨fun _ hx => near hp H hf hy hz hd hc hj hx,
    fun _ hx hn => pull_energy hp H hy hz hj hx hn⟩

end
end MIPStar.Connes.ATCutPad
