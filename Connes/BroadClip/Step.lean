module

public import Connes.BroadClip.Batch

@[expose] public section
/-! Use the same threshold in [1/2,15/16] for the whole family. -/
namespace MIPStar.Connes.BroadClip
open ThomGame.Analysis Refine
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

structure Step (β K A r e C L r' y C' L' : ℝ) : Prop where
  pos : 0 < r
  out : 0 ≤ y
  row : 2*r ≤ r'
  leakage : 2*spill K A L ≤ L'
  coverage : C + 32*price r β e ≤ C'
  energy : 19*price r β e*scale r β ≤ y^2

variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d} {β A K r e C L r' y C' L' : ℝ}
  {c : Channel U β} {R : Fin n → CMatrix d}

theorem threshold [NeZero h] (X : Fin n → CMatrix d) (hp : ∀ i, 0 ≤ X i)
    (hu : ∀ i, X i ≤ 1) (U : Fin h → UnitaryMatrix d)
    (he : 0 ≤ y) {E P : ℝ} (hE : (∑ i, matrixCoordinateEnergy U (X i)) ≤ E)
    (hP : (∑ i, matrixCoordinateEnergy U (X i)) +
      (∑ i, Pulse.variance (X i)/2) ≤ P)
    {a B : ℝ} (ha : 0 < a) (hb : a < 15/16) (hB : 0 ≤ B)
    (hW : 9/2 ≤ B * (curve (15/16)-curve a)^2) (ht : B*P*E ≤ y^2) :
    ∃ t ∈ Set.Icc a (15/16), (∑ i, matrixCoordinateEnergy U (matrixSpectralCut (X i) t)) ≤ y := by
  have hn := Finset.sum_nonneg (s:=Finset.univ) fun i _ => matrixCoordinateEnergy_nonneg U (X i)
  have hv := Finset.sum_nonneg (s:=Finset.univ) fun i _ =>
    div_nonneg (Pulse.variance_nonneg (hp i) (hu i)) (show (0:ℝ) ≤ 2 by norm_num)
  refine choose_cut X (fun i => (hp i).isSelfAdjoint.isHermitian) hp hu U ha.le
    (by norm_num) hb he ?_
  have h := mul_le_mul hP hE hn ((add_nonneg hn hv).trans hP)
  have hs := mul_le_mul hW h (mul_nonneg (add_nonneg hn hv) hn) (mul_nonneg hB (sq_nonneg _))
  linarith only [hs,mul_le_mul_of_nonneg_right ht (sq_nonneg (curve (15/16)-curve a))]

theorem broad [NeZero d] [NeZero h] (g : Guard c R K A) (b : Batch U R r e C L)
    (s : Step β K A r e C L r' y C' L') : Nonempty (Batch U R r' y C' L') := by
  have hp (i : Fin n) : 0 ≤ image c b i := c.pos _ (b.proj i).nonneg
  have hu (i : Fin n) : image c b i ≤ 1 := Pulse.map_le c (b.proj i).le_one
  obtain ⟨hE,hP⟩ := variance_price g.profile b.proj s.pos b.row b.energy
  obtain ⟨t,ht,h⟩ := threshold (image c b) hp hu U s.out hE hP
    (a:=1/2) (by norm_num) (by norm_num) (by norm_num : (0:ℝ) ≤ 19)
    (by norm_num [curve]) s.energy
  let Q := fun i => matrixSpectralCut (image c b i) t
  have hq (i : Fin n) : IsStarProjection (Q i) :=
    matrixSpectralCut_isStarProjection (hp i).isSelfAdjoint.isHermitian t
  have hs (i : Fin n) : Q i ≤ (2:ℝ) • image c b i := by
    have ha := (smul_le_smul_of_nonneg_right ht.1 (hq i).nonneg).trans
      (Refine.cut_scale (hp i) (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) ht.1))
    have hh := smul_le_smul_of_nonneg_left ha (show 0 ≤ (2:ℝ) by norm_num)
    rwa [smul_smul,show (2:ℝ)*(1/2) = 1 from by norm_num,one_smul] at hh
  refine ⟨Q,hq,?_,h,?_,?_⟩
  · have hn := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hs i
    rw [←Finset.smul_sum] at hn
    refine hn.trans ((smul_le_smul_of_nonneg_left (row_image c b.row)
      (show 0 ≤ (2:ℝ) by norm_num)).trans ?_)
    rw [smul_smul]
    exact smul_le_smul_of_nonneg_right s.row zero_le_one
  · have hv := (prices b g.profile s.pos).2.1
    rw [←Finset.sum_div] at hv
    have hc := Cooling.common c b.P b.proj (show (0:ℝ) < 1/16 by norm_num)
      (t:=t) (by linarith only [ht.2])
    refine le_trans hc ((add_le_add b.coverage ?_).trans s.coverage)
    unfold image at hv
    linarith only [hv]
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun i _ => leak_mono (g.pos i) (hs i)
  simp only [leak,mul_smul_comm,normalizedTrace_real_smul,←Finset.mul_sum] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left (family_shift b g) (by norm_num)).trans s.leakage)

end
end MIPStar.Connes.BroadClip
