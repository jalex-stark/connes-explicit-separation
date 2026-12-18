module

public import Connes.Layered.Dilute
public import Connes.ATCutCredit.Numeric
public import Connes.ATCutCredit.Rounding
public import Connes.ATCutCredit.Hard
public import Connes.ProbeWindow.Rounding

@[expose] public section
/-! Apply the cubic integration formula to one correction. -/
namespace MIPStar.Connes.ATCutCredit

open ThomGame.Analysis Refine
open Pulse (Profile)
open Layered (dilute energy)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ} {U : Fin h → UnitaryMatrix d} {v : ℝ}
variable {c : Channel U v} {p q : CMatrix d} {j : ℕ} {m t η : ℝ}

theorem movement {Y : CMatrix d} (hp : IsStarProjection p) (hY : Matrix.IsHermitian Y)
    (hm : 0 ≤ m) (ht : t ≤ (1/2)^70*m)
    (hx : hsNorm (Y-p)^2 ≤ move (cap j*m) t)
    {s : ℝ} (hs : s ∈ Set.Icc (lo j) (hi j)) :
    hsNorm (matrixSpectralCut Y s-p) ≤ step j * Real.sqrt m := by
  have hb : hsNorm (matrixSpectralCut Y s-p)^2 ≤ (step j * Real.sqrt m)^2 := by
    rw [mul_pow,Real.sq_sqrt hm]
    by_cases hj : j = 0
    · subst j
      have h := ProbeWindow.round_le hY hp s hs
      norm_num [move,cap,step] at hx ⊢
      linarith only [h,hx,hm,ht]
    have hw : s ∈ Set.Icc (1/16:ℝ) (15/16) := by
      unfold lo hi at hs
      split_ifs at hs <;> first | contradiction | exact hs |
        exact ⟨le_trans (by norm_num) hs.1,hs.2⟩
    have h := round_le hY hp s hw
    simp only [move,cap,step,ite_eq_right hj] at hx ⊢
    linarith only [h,hx,hm,ht]
  exact le_of_sq_le_sq hb (mul_nonneg (step_pos _).le (Real.sqrt_nonneg _))

theorem one [NeZero d] [NeZero h] (a : Profile c) (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hm : m = (normalizedTrace p).re) (ht : t = η*m)
    (hj : j < 5) (ht0 : 0 ≤ t) (ht1 : t ≤ (1/2)^70*m)
    (good : Uniform η c p) (hle : q ≤ layer c j p)
    (he : matrixCoordinateEnergy (dilute U) q ≤ rate j*t)
    (he' : matrixCoordinateEnergy (dilute U) q ≤ cap j*m) :
    ∃ w, IsStarProjection w ∧ (j < 4 → w ≤ layer c (j+1) p) ∧
      matrixCoordinateEnergy (dilute U) w ≤ rate (j+1)*t ∧
      matrixCoordinateEnergy (dilute U) w ≤ cap (j+1)*m ∧
      hsNorm (w-q) ≤ step j * Real.sqrt m := by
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
    hn.trans (min_le_right _ _),movement hq hy.isSelfAdjoint.isHermitian h0 ht1 ?_ hs⟩
  unfold move at hx ⊢
  linarith only [hx,he']

end MIPStar.Connes.ATCutCredit
