module

public import Connes.Accel.Base
public import Connes.Weighted.Block

@[expose] public section
/-! Weighted sharp heat estimates, using the two lists of local
relations at each matrix to invoke the two pointwise gaps. -/
namespace MIPStar.Connes.Accel

open ThomGame.Analysis Crown Weighted
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {d n k m : ℕ} {B : Base d} {X : CMatrix d} {a : ℝ}

private theorem local_error (m : ℕ) (ha : 0 ≤ a) :
    (512 * budget (m+70) a)^2 ≤ (budget (m+61) a)^2 :=
  pow_le_pow_left₀ (mul_nonneg (by norm_num) (budget_nonneg _ ha))
    (budget_scale (m:=9) ha (by norm_num) (by omega)) _

private theorem local_shears (h : Tested B X (budget (m+70) a))
    (ha : 0 ≤ a) (hx : IsSelfAdjoint X) :
    Gap B.shears (budget (m+61) a) X := by
  have he := budget_nonneg (m+70) ha
  have u := shear_mixed B.shears hx he h.shear
  have hy := sq_nonneg (Real.sqrt (matrixCoordinateEnergy B.shears X)/16 -
    512 * budget (m+70) a)
  have hn := matrixCoordinateEnergy_nonneg B.shears X
  rw [sub_sq,div_pow,Real.sq_sqrt hn] at hy
  rw [Gap,cost_egy]
  linarith only [u,hy,hn,local_error m ha,
    mul_nonneg he (Real.sqrt_nonneg (matrixCoordinateEnergy B.shears X))]

variable [NeZero d]
private theorem local_powers (h : Tested B X (budget (m+70) a))
    (ha : 0 ≤ a) (hx : IsSelfAdjoint X) :
    Gap B.powers (budget (m+61) a) X := by
  have t := FiveSharp.pointwise B X (h.shift_bound hx)
  rw [Gap,cost_egy]
  linarith only [t,local_error m ha,sq_nonneg (budget (m+70) a)]

private theorem local_path {r : ℕ} [NeZero r] (hn : n = 2^21) (hm : m ≤ 5000)
    (U : Fin r → UnitaryMatrix d) (X : CMatrix d) (ha : 0 ≤ a) (hx : hsNorm X ≤ 2*a)
    (p : Path U n (budget (m+61) a) X) : Estimate U n (budget (m+61) a) X := by
  apply p.estimate hn (budget_nonneg _ ha)
  have h0 : cost U X ≤ (2*a)^2 := by
    rw [cost_egy]
    exact (matrixCoordinateEnergy_le_hsNorm_sq U X).trans (pow_le_pow_left₀ (hsNorm_nonneg _) hx 2)
  apply (mul_le_mul_of_nonneg_left h0 (tiny_pos _).le).trans
  rw [budget_sq,show tiny 10840 * (2*a)^2 = 2^2 * budget 10840 (a^2) by rw [budget]; ring]
  exact budget_shift (sq_nonneg _) (by omega)

theorem weighted_step (hn : n = 2^21) (hm : m ≤ 5000)
    (h : Paid B n k (budget (m+70) a) X) (ha : 0 ≤ a)
    (hp : 0 ≤ X) (hu : X ≤ 1) (hx : hsNorm X ≤ 2*a) :
    Motion B.G (budget (m+61) a) X (Weighted.block B n X) := by
  have v := h.at_track (budget_nonneg _ ha) hp hu
  have hT : Estimate B.shears n (budget (m+61) a) X := by
    apply local_path hn hm _ _ ha hx
    intro i hi
    obtain ⟨u,y⟩ := v (0,⟨i,Nat.lt_succ_of_lt hi⟩)
    exact local_shears u ha y
  have hX : Estimate B.powers n (budget (m+61) a) X := by
    apply local_path hn hm _ _ ha hx
    intro i hi
    obtain ⟨u,y⟩ := v (1,⟨i,Nat.lt_succ_of_lt hi⟩)
    exact local_powers u ha y
  have hH : Estimate B.powers n (budget (m+61) a) (B.middle n X) := by
    rw [← mid_eq]
    apply local_path hn hm _ _ ha (((sound_mid B n).hs X).trans hx)
    intro i hi
    obtain ⟨u,y⟩ := v (2,⟨i,Nat.lt_succ_of_lt hi⟩)
    exact local_powers u ha y
  have he : budget (m+70) a ≤ 16 * budget (m+61) a := by
    linarith only [budget_le (m:=m+70) (n:=m+61) ha (by omega),budget_nonneg (m+61) ha]
  apply base_motion B X hn.le (budget_nonneg _ ha) hX hT hH
  · obtain ⟨u,y⟩ := v (0,Fin.last _)
    exact u.other y he hT.root
  · obtain ⟨u,y⟩ := v (2,Fin.last _)
    exact u.inverse_small y (budget_nonneg _ ha) he

#print axioms weighted_step
end MIPStar.Connes.Accel
