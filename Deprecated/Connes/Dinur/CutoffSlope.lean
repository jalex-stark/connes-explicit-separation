import Connes.Dinur.CutoffSlope

/-! Declarations formerly in `Connes.Dinur.CutoffSlope` that no main theorem uses. -/

/-! Scalar consequences of the integrating factor and of the three affine
bounds on its second derivative. Cubic envelopes are checked separately. -/
namespace MIPStar.Connes.Dinur.CutoffSlope
noncomputable section
set_option maxHeartbeats 1500000

/-- Price for the joint energy and variance after the block estimates. -/
theorem allocation {t ce cv A M D x : ℝ}
    (hc : 0 ≤ cv)
    (coef : cv ≤ (2*ce+cv)/t)
    (mass : A+M ≤ 2*D) (amt : A ≤ 2*D) :
    ce*(A/t+x) + cv*((M+A/t)/2) ≤ ((2*ce+cv)/t)*D + ce*x := by
  have q := mul_nonneg (sub_nonneg.mpr coef) (sub_nonneg.mpr amt)
  have r := mul_nonneg hc (sub_nonneg.mpr mass)
  rw [div_eq_mul_inv] at q
  simp only [div_eq_mul_inv]
  norm_num at *
  linarith only [q,r]

theorem parameters :
    price*(1-1/14.8)/1.977^2 = 4715000/16068397 ∧
    (4715000/16068397:ℝ) ≤ (2*2.025+4715000/16068397)/14.8 := by
  norm_num [price]

#print axioms allocation
#print axioms parameters

end
end MIPStar.Connes.Dinur.CutoffSlope
