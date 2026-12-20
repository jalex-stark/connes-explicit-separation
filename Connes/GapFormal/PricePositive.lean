import Connes.GapFormal.PriceQuadratic
import Connes.GapFormal.PriceExpand
import Connes.GapFormal.PriceDiagX
import Connes.GapFormal.PriceDiagZ
import Connes.GapFormal.PriceDiscZ

/-! Dinur/paper/costweighted.tex eq:bothprice. Three intervals
suffice for the determinant, one for each diagonal. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Channel.Fee
open Leakage Hash
set_option maxHeartbeats 1800000

/-- Both diagonal coefficients and the determinant satisfy the sign conditions (eq:bothprice). -/
lemma all_poly (t : ℝ) (h : t ∈ Set.Icc (0:ℝ) (1+ε)) :
    0 ≤ diagX t ∧ 0 ≤ diagZ t ∧ 0 ≤ discZ t := by
  have e : t ≤ 127649/127000 :=
    h.2.trans_eq (by norm_num [ε,scale,m,chi])
  refine ⟨diagX_0 t h.1 e,diagZ_0 t h.1 e,?_⟩
  rcases le_total t (127649/508000) with l|l
  · exact discZ_0 t h.1 l
  rcases le_total t (127649/254000) with k|k
  · exact discZ_1 t l k
  exact discZ_2 t k e

/-- Verify the cleared inequality on the kernel using the chosen inverse value (eq:bothprice). -/
lemma at_zero (i j : ℝ) : 0 ≤ cleared 0 i j + extra 0*cap 0*j^2 := by
  have e := calcZ 0
  norm_num [edge] at e
  have h : 0 ≤ rawZ 0 + diagZ 0*100 := by norm_num [rawZ,diagZ]
  rw [calcF,← e]
  norm_num [cap,diagX,offX]
  convert mul_nonneg h (sq_nonneg j) using 1
  ring

/-- Verify the cleared inequality on the whole closed spectral interval (eq:bothprice). -/
theorem tested (t i j : ℝ) (h : t ∈ Set.Icc (0:ℝ) (1+ε)) :
    0 ≤ cleared t i j + extra t*cap t*j^2 := by
  by_cases he : t = 0
  · subst t; exact at_zero i j
  obtain ⟨a,b,c⟩ := all_poly t h
  have v := edge_pos h he
  have d : 0 ≤ edge t*diagX t*diagZ t-(edge t*offX t)^2 := by
    convert mul_nonneg v.le c using 1
    rw [calcD]; ring
  have e := positive_form (mul_nonneg v.le a) b d i j
  apply nonneg_of_mul_nonneg_right _ v
  rw [calcF,cap,if_neg he]
  rw [calcZ] at e
  convert e using 1
  field_simp
  ring

#print axioms all_poly
#print axioms tested
end MIPStar.GapFormal.ScalePrice.Channel.Fee
