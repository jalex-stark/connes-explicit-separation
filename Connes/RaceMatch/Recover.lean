module

public import Connes.RaceMatch.Data

@[expose] public section
/-! Normalize and recover as in Snap. The error sign is sufficient
for recovery and no condition on the compression stage is required. -/
namespace MIPStar.Connes.RaceMatch
open Matrix ThomGame.Analysis Crown Terminal Finset
open RatioMatch (window ratio budget price_le times cancel pos sq_ratio)
open Twins (scale_hs scale_root)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m h : ℕ} {W : Fin h → UnitaryMatrix m} {n : ℕ}
    {A B X Y V : CMatrix m} {δ b g : ℝ} {w : Window}

variable {r : Plan} {β : ℝ} {d : ℕ}
section
variable [NeZero d]
theorem normalize (hr : Data r g) [NeZero m] {W : Fin h → UnitaryMatrix m}
    (hs : ScaledSmooth r d W) :
    Normal r.p (window d m r.w) (ratio d m*r.o) W := by
  intro X hx
  obtain ⟨Y, hy, hdist, he⟩ := hs X hx
  have hp : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos m))
  have hn := Real.sqrt_nonneg (d : ℝ)
  refine ⟨Y, hy, ?_, ?_⟩
  · have ht := mul_le_mul_of_nonneg_left hdist hn
    rw [scale_hs, mul_add, mul_left_comm (Real.sqrt d) 256, scale_root] at ht
    apply (mul_le_mul_iff_right₀ hp).mp
    change _ ≤ Real.sqrt m * (_ + ratio d m * r.w.buffer)
    rw [mul_add,← mul_assoc _ _ r.w.buffer,times,hr.factor]
    linarith only [ht,mul_le_mul_of_nonneg_left hr.buffer hn]
  · have ht := mul_le_mul_of_nonneg_left he hn
    rw [scale_root] at ht
    apply (mul_le_mul_iff_right₀ hp).mp
    rw [←mul_assoc,times]
    exact ht.trans (mul_le_mul_of_nonneg_left hr.output hn)

variable [NeZero h] {U : Fin h → UnitaryMatrix d}

theorem normalized (hr : Data r g) (C : HalfStack.Stacked U r.γ r.Y g (FullCap.price d m r.b) n m)
    (hu : Thermal.Ready U β) (hb : β ≤ r.β) :
    Normal r.p (window d m r.w) (ratio d m*r.o) C.R.v := by
  letI := C.dim_nonzero
  have hg : 0 < r.γ := hr.gamma
  have he : 0 ≤ r.e := hr.ep
  apply normalize hr
  obtain ⟨F,hf,_,hw⟩ := hu
  have hβ : r.γ⁻¹ * β ≤ r.f :=
    (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hg.le)).trans hr.charge
  intro X hx
  obtain ⟨Z,hz,hd,hZ⟩ := Rim.transfer_ucp C.R (inv_pos.mpr hg) C.sum_le he
    (C.sum_energy.trans hr.length) F hf hw X hx
  rw [Thermal.coefficient] at hd
  refine ⟨Z,hz,?_,?_⟩
  · change _ ≤ 256 * Real.sqrt (matrixIntertwiningEnergy d C.R.v C.R.v X) + (256*r.e+r.f)
    linarith only [hd,hβ]
  exact hZ.trans (add_le_add le_rfl hβ)

end
open Spare (Recovered)
open Snap (Model)
section
variable [NeZero d] [NeZero m] [NeZero h]

omit [NeZero h] in
theorem smooth_distance (hr : Data r g) {v : Fin h → UnitaryMatrix m}
    (S : Remedy.Strong v g (FullCap.price d m r.b)) (hs : Normal r.p (window d m r.w) (ratio d m*r.o) v)
    (M : Model (window d m r.w) S.W) (X : CMatrix m) (hx : matrixOpNorm X ≤ 1) :
    ∃ Z ∈ M.D, matrixOpNorm Z ≤ 1 ∧ rectHSNorm m (M.L*X*M.Lᴴ - Z) ≤
      r.p.factor * Real.sqrt (matrixCoordinateEnergy v X) + ratio d m*r.p.error := by
  letI := S.pos
  obtain ⟨Y,hy,hq,he⟩ := hs X hx
  have ht : Real.sqrt (matrixCoordinateEnergy S.W Y) ≤ (window d m r.w).root :=
    Real.sqrt_le_iff.mpr ⟨root hr d m,by linarith only [(Real.sqrt_le_iff.mp he).2,S.upper Y hy,edit hr d m]⟩
  obtain ⟨Z,hz,hn,hd⟩ := M.distance Y hy ht
  have hl : Move.Small M.L := Move.small_pi (by rw [M.iso]; exact .one _)
  have hs' := hl.shrink m (X - Y)
  rw [Matrix.mul_sub,Matrix.sub_mul,rectHSNorm_eq_hsNorm] at hs'
  refine ⟨Z,hz,hn,(Spare.triangle _ _ _ _).trans (add_le_add (hs'.trans
    hq) hd) |>.trans ?_⟩
  have hc := mul_le_mul_of_nonneg_left hr.distance (pos (d:=d) (m:=m)).le
  change _ ≤ _ + ratio d m*r.p.error
  rw [add_assoc]
  exact add_le_add le_rfl (by rw [mul_add] at hc;exact hc)

end

theorem recover [NeZero d] [NeZero m] [NeZero h] {v : Fin h → UnitaryMatrix m}
    (hr : Data r g) (hp : 0 ≤ r.p.error) (S : Remedy.Strong v g (FullCap.price d m r.b))
    (hm : m ≤ 3*d) (hs : Normal r.p (window d m r.w) (ratio d m*r.o) v)
    (M : Model (window d m r.w) S.W) :
    Nonempty (Recovered r.p d (Fin.append v v)) := by
  letI := S.pos
  refine ⟨⟨M.N,M.pos,M.L,M.iso,M.D,?_,?_⟩⟩
  · intro X hx
    obtain ⟨Z,hz,hzn,hq⟩ := smooth_distance hr S hs M X hx
    refine ⟨Z,hz,hzn,?_⟩
    rw [Stack.repeat_energy,Move.scale_norm (d := m) d,
      Move.scale_energy (d := m) d,matrixIntertwiningEnergy_eq_coordinate,
      Real.sqrt_mul (by positivity)]
    apply (mul_le_mul_of_nonneg_left hq (Real.sqrt_nonneg _)).trans
    rw [mul_add,mul_left_comm _ r.p.factor]
    rw [←mul_assoc _ _ r.p.error,cancel,one_mul]
  · intro X hd hx
    rw [Stack.repeat_energy,Move.scale_energy (d := m) d,matrixIntertwiningEnergy_eq_coordinate]
    refine Real.sqrt_le_iff.mpr ⟨hp,?_⟩
    have ht := M.energy X hd hx
    have hl := S.lower (M.Lᴴ*X*M.L)
    have hu : matrixCoordinateEnergy v (M.Lᴴ*X*M.L) ≤ ratio d m ^ 2 * r.p.error^2 := by
      linarith only [ht,hl,price_le hm r.w,mul_le_mul_of_nonneg_left hr.energy
        (sq_nonneg (ratio d m))]
    apply (mul_le_mul_of_nonneg_left hu (show (0:ℝ) ≤ m/(d:ℝ) by positivity)).trans_eq
    rw [←mul_assoc,sq_ratio]
    have hm' : (m:ℝ) ≠ 0 := (Nat.cast_pos.mpr (NeZero.pos m)).ne'
    have hd' : (d:ℝ) ≠ 0 := (Nat.cast_pos.mpr (NeZero.pos d)).ne'
    field_simp

end
end MIPStar.Connes.RaceMatch
