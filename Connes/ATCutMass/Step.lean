module

public import Connes.ATCutMass.Movement

@[expose] public section
/-! Keep both ATCutCredit rate certificates. For the first cut, apply
the inverse-channel estimate before forgetting the threshold. -/
namespace MIPStar.Connes.ATCutMass

open ThomGame.Analysis
open Refine (Channel)
open Pulse (Profile)
open Layered (dilute energy)
open BroadClip (PairBound)
open ATCutCredit (cap layer rate Uniform within move noise charge window cap_pos rate_pos extend)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ} {U : Fin h → UnitaryMatrix d} {v : ℝ}
variable {c : Channel U v} {p q : CMatrix d} {j : ℕ} {m t η : ℝ}

noncomputable def step (j : ℕ) : ℝ := if j = 0 then 11/64 else 1/256

theorem one [NeZero d] [NeZero h] (a : Profile c) (k : PairBound c (2^26)) (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hm : m = (normalizedTrace p).re) (ht : t = η*m)
    (hj : j < 5) (ht0 : 0 ≤ t) (ht1 : t ≤ (1/2)^70*m)
    (good : Uniform η c p) (hle : q ≤ layer c j p)
    (he : matrixCoordinateEnergy (dilute U) q ≤ rate j*t)
    (he' : matrixCoordinateEnergy (dilute U) q ≤ cap j*m) :
    ∃ w, IsStarProjection w ∧ (j < 4 → w ≤ layer c (j+1) p) ∧
      matrixCoordinateEnergy (dilute U) w ≤ rate (j+1)*t ∧
      matrixCoordinateEnergy (dilute U) w ≤ cap (j+1)*m ∧
      hsNorm (w-q) ≤ step j * Real.sqrt m := by
  by_cases hzero : j = 0
  case neg =>
    simpa only [step,ATCutCredit.step,ite_eq_right hzero] using
      ATCutCredit.one a hp hq hm ht hj ht0 ht1 good hle he he'
  have h := hle.trans (within c hp.nonneg j hj)
  have h0 : 0 ≤ m := hm.symm ▸ (Complex.nonneg_iff.mp (normalizedTrace_nonneg _ hp.nonneg)).1
  let B := min (rate (j+1)*t) (cap (j+1)*m)
  have hB : 0 ≤ B := le_min (mul_nonneg (rate_pos hj).le ht0)
    (mul_nonneg (cap_pos _).le h0)
  have hy := c.pos q hq.nonneg
  have hu := Pulse.map_le c hq.le_one
  have hz : matrixCoordinateEnergy U (c.F q) ≤ noise t := by
    rw [noise,ht,hm]
    exact good.small q hq h
  have hx : hsNorm (c.F q-q)^2 ≤ move (matrixCoordinateEnergy (dilute U) q) t := by
    rw [move,energy,ht,hm]
    linarith only [good.close q hq h]
  have hk := charge hj he he' ht1 (matrixCoordinateEnergy_nonneg _ _) hz hx
    (Pulse.profile a hq) (Pulse.variance_nonneg hy hu)
  have hw := window hj
  obtain ⟨s,hs,hs'⟩ := BroadClip.choose_cut (fun _ : Unit => c.F q)
    (fun _ => hy.isSelfAdjoint.isHermitian) (fun _ => hy) (fun _ => hu) U
    hw.1 hw.2.1 hw.2.2.1 (show 0 ≤ 16*B by positivity)
    (by simpa only [Fintype.sum_unique] using! hk)
  simp only [Fintype.sum_unique] at hs'
  have hn : matrixCoordinateEnergy (dilute U) (matrixSpectralCut (c.F q) s) ≤ B := by
    rw [energy]
    linarith only [hs']
  refine ⟨_,matrixSpectralCut_isStarProjection hy.isSelfAdjoint.isHermitian _,
    fun hj' => extend c hq.nonneg hle ((hw.2.2.2 hj').trans hs.1),hn.trans (min_le_left _ _),
    hn.trans (min_le_right _ _),?_⟩
  subst j
  refine movement a k hq h0 ht1 hz ?_ hs (hn.trans (min_le_right _ _))
  unfold move at hx ⊢
  linarith only [hx,he']

end MIPStar.Connes.ATCutMass
