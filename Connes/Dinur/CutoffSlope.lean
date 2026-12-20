import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scalar consequences of the integrating factor and of the three affine
bounds on its second derivative. Cubic envelopes are checked separately. -/
namespace MIPStar.Connes.Dinur.CutoffSlope
noncomputable section
set_option maxHeartbeats 1500000

/-- Input the integrating factor equation, its derivative and a local cubic bound. -/
theorem localBound {u a b v d f g C : ℝ} (hp : 0 < u)
    (al : 0 ≤ a) (ah : a ≤ 1) (bp : 0 ≤ b)
    (eqn : u*v-a*b=f) (diff : u*d+(1-a)*v=g)
    (bound : u*g-(1-a)*f ≤ C*u^2) : d ≤ C := by
  have non := mul_nonneg (sub_nonneg.mpr ah) (mul_nonneg al bp)
  rw [← eqn,← diff] at bound
  apply le_of_mul_le_mul_left _ (show 0 < u^2 by positivity)
  linarith only [bound,non]

def w : ℝ := 122/1977
def height : ℝ := 1.405
def price : ℝ := 1.23
def rising : ℝ := 3.55
def falling : ℝ := 8.02

/-- Integral of the affine bound from 1-x to 1 on the last two pieces. -/
def middle (x : ℝ) :=
  height*x-rising/2*(x-w)^2-falling/2*w^2

def charge (x : ℝ) :=
  if x ≤ w then (height-falling*(w-x/2))*x
  else if x ≤ 1/5 then middle x
  else middle (1/5) + price*(x-1/5)

theorem middleBound (x : ℝ) : middle x ≤ price*x := by
  unfold middle height price rising falling w
  nlinarith only [sq_nonneg ((3.55:ℝ)*x-(3.55*(122/1977)+1.405-1.23))]

theorem chargeBound {x : ℝ} (hx : 0 ≤ x) : charge x ≤ price*x := by
  unfold charge
  split
  next h =>
    apply mul_le_mul_of_nonneg_right _ hx
    unfold height falling price
    unfold w at *
    linarith only [h]
  next =>
    split
    · exact middleBound x
    · linarith only [middleBound (1/5)]

/-- Input the integrated derivative inequality. -/
theorem lower {u v t γ : ℝ} (hu : u ≤ 1) (gain : γ ≤ t)
    (h : t - v ≤ charge (1-u)) : γ - price*(1-u) ≤ v := by
  linarith only [gain,h,chargeBound (sub_nonneg.mpr hu)]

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

#print axioms localBound
#print axioms middleBound
#print axioms chargeBound
#print axioms lower
#print axioms allocation
#print axioms parameters

end
end MIPStar.Connes.Dinur.CutoffSlope
