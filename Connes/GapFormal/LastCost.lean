import Connes.GapFormal.SupportTune

/-! Dinur/paper/costdirect.tex, last claim on the full vector.
Keep the P component inside the mixed-law decoder cost until splitting
off its square root, so P and the pilot receive their separate prices. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Transfer Real
set_option maxHeartbeats 1400000

variable {t : Tariff} {f : Fees t} (b : Tuning f) (e : Ledger)

/-- Root bound for the decoder loss in the mixed law (sec:direct). -/
def Ledger.radius (t : Tariff) := √(t.T*e.mixed)

/-- Subadditivity of the square root on nonnegative terms (sec:direct). -/
lemma root_sum {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    √(x+y) ≤ √x+√y := by
  rw [sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [add_sq,sq_sqrt hx,sq_sqrt hy]
  linarith only [show 0 ≤ √x*√y by positivity]

namespace Tuning
include b

/-- Absorb the mixed-law feedback into the three terms of the last-claim price (sec:direct). -/
theorem combine : W.extra t*e.radius (t:=t)+b.p*√e.P+t.ar*√e.A ≤ e.last t := by
  have ht := t.pos.2.2.1.le
  have hp := e.pos.1
  have hi := W.mixWeights.1.le
  have hr := e.rest_nn
  have hx := mul_le_mul_of_nonneg_left (root_sum (mul_nonneg (mul_nonneg ht hi) hp)
    (mul_nonneg ht hr)) (W.extra_nn t)
  rw [sqrt_mul (mul_nonneg ht hi),sqrt_mul ht e.rest] at hx
  have hl := le_sqrt_of_sq_le b.left
  have hj : W.extra t*√t.T ≤ √t.dj := by
    apply le_sqrt_of_sq_le
    rw [mul_pow,sq_sqrt ht]
    exact b.right
  have h₁ := mul_le_mul_of_nonneg_right hl (sqrt_nonneg e.P)
  have h₂ := mul_le_mul_of_nonneg_right hj (sqrt_nonneg e.rest)
  unfold Ledger.radius Ledger.last Ledger.mixed
  rw [mul_add,← mul_assoc,sqrt_mul t.pos.2.2.2.1,sqrt_mul t.pos.2.2.2.2.1]
  linarith only [hx,h₁,h₂]

/-- Sum of the three last-readout payments, prior to any transcript losses (sec:direct). -/
theorem last_cost {Lp Dp La Da : ℝ}
    (hl : 0 ≤ Lp) (hd : 0 ≤ Dp) (ha : 0 ≤ La) (hv : 0 ≤ Da)
    (hp : e.P = t.k*Lp+Dp) (he : e.A = t.k*La+Da) :
    W.extra t*e.radius (t:=t) +
      (W.lineScale*√((1+1/(f.tp-1))*Lp+f.TP*Dp)+W.lineDrift*√Dp) +
      (√(f.g*f.TA*La+max (628/1000) (f.TA/2)*Da)+√((628/1000/2)*Da)) ≤
    e.last t := by
  have ht := f.shiftP.slope
  have hp' := b.pure.bound hl hd
    (add_nonneg zero_le_one (div_nonneg zero_le_one (sub_nonneg.mpr ht.le)))
    (f.pure.pos.trans f.pure.cost).le t.pos.1.le
  have ha' := b.last.bound ha hv (zero_lt_one.trans f.last.pos).le
    (le_max_of_le_left (by norm_num)) t.pos.1.le
  rw [← hp] at hp'
  rw [one_mul,← he] at ha'
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 628/1000/2)]
  refine le_trans ?_ (b.combine e)
  exact add_le_add (add_le_add_right ((add_le_add
    (mul_le_mul_of_nonneg_right b.scale (sqrt_nonneg _))
    (mul_le_mul_of_nonneg_right b.drift (sqrt_nonneg _))).trans hp') _)
    ((add_le_add_right (mul_le_mul_of_nonneg_right b.add (sqrt_nonneg _)) _).trans ha')

end Tuning
#print axioms Tuning.combine
#print axioms Tuning.last_cost
end MIPStar.GapFormal.ScalePrice
