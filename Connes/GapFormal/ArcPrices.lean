import Connes.GapFormal.ArcEnd

/-! costfirst.tex. Scalar charges for the two paths before averaging orientations. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First.Arc
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open HS Matrix Finset Real Decoder
open scoped Kronecker MatrixOrder ComplexOrder Classical
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
variable {F G L A B T U ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]


/-- Charge a one-sided initial discrepancy to the four observed costs (sec:intermediate). -/
lemma one_tariff {i u c z p a : ℝ} (hz : 0 ≤ z) (hp : 0 ≤ p) (ha : 0 ≤ a)
    (h : √u ≤ √z+√p+√a) (k : i ≤ 5/3*(u+192*c)) :
    41/20*i ≤ 7*z+11*p+21*a+656*c := by
  have e := (sqrt_le_iff.mp h).2
  have f : (√z+√p+√a)^2 ≤ 2*z+3*p+6*a := by
    linarith only [sq_sqrt hz,sq_sqrt hp,sq_sqrt ha,sq_nonneg (2*√z-3*√p),
      sq_nonneg (2*√z-6*√a),sq_nonneg (3*√p-6*√a)]
  linarith only [e,f,k,hz,hp,ha]

/-- Combine the two initial discrepancies and their direct comparison (sec:intermediate). -/
lemma pair_tariff {r i j b : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) (hb : 0 ≤ b)
    (h : √r ≤ √i+√b+√j) :
    r ≤ 99/100*(41/20*i+41/20*j+100*b) := by
  have e := (sqrt_le_iff.mp h).2
  linarith only [e,sq_sqrt hi,sq_sqrt hj,sq_sqrt hb,hi,hj,hb,
    sq_nonneg (√i-√j),sq_nonneg (√i+√j-80*√b)]

/-- Pay simultaneously for decoder failure and the first line comparisons (sec:intermediate). -/
lemma pilot_tariff {z x p : ℝ} (hp : 0 ≤ p)
    (hx : x ≤ 2*21^2*p)
    (hz : (1-4/1000)*√z ≤ √(2*p)+4/1000*√x) :
    x+7*z+11*p ≤ 911*p := by
  have a := sqrt_le_sqrt hx
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2*21^2)] at a
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] at hz
  have i := mul_le_mul_of_nonneg_right (show √(2:ℝ) ≤ 142/100 from
    sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩) (sqrt_nonneg p)
  have j := mul_le_mul_of_nonneg_right (show √((2:ℝ)*21^2) ≤ 30 from
    sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩) (sqrt_nonneg p)
  have k : √z ≤ 31/20*√p := by linarith only [hz,a,i,j,sqrt_nonneg p]
  have l := (sqrt_le_iff.mp k).2
  rw [mul_pow,sq_sqrt hp] at l
  linarith only [hx,l,hp]

#print axioms one_tariff
#print axioms pair_tariff
#print axioms pilot_tariff
end MIPStar.GapFormal.ScalePrice.First.Arc
