import Connes.GapFormal.SuccessMean
import Connes.GapFormal.LastCost

/-! Dinur/paper/costdirect.tex, last claim on the full vector.
Lift all five terms over the same mixture and use the cutoff once. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

open Real

namespace W

/-- Pay for half the vector displacement with the separation bound (sec:direct). -/
lemma move_half {x y : ℝ} (h : x ≤ 1256/1000*y) :
    √x/2 ≤ √((628/1000/2)*y) := by
  have e := sqrt_le_sqrt (show x ≤ 2^2*((628/1000/2)*y) by linarith only [h])
  rw [sqrt_mul (sq_nonneg _),sqrt_sq (by norm_num : (0:ℝ) ≤ 2)] at e
  linarith only [e]

/-- Convert an endpoint motion allowance to the line drift coefficient (sec:direct). -/
lemma drift_le {x y : ℝ} (h : x ≤ (628/1000)/(1-s₀)*y) :
    (1/2+1/√2)*√x ≤ lineDrift*√y := by
  rw [lineDrift,mul_assoc,← sqrt_mul (by norm_num [s₀] : 0 ≤ (628/1000)/(1-s₀))]
  exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt h) (by positivity)

/-- Absorb the last-claim correction using the cutoff and line scale (sec:direct). -/
lemma cutoff_le {t : Tariff} {l x v : ℝ}
    (h : (1-cutoff)*l ≤ √2*lineCut*x+cutoff*((1+centerDrift t)*v)) :
    l+x ≤ extra t*v+lineScale*x := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr cutoff_range.2)
  conv_rhs => rw [extra,lineScale,mul_add (1-cutoff) _ (_*_),
    ← mul_assoc (1-cutoff) _ v,mul_div_cancel₀ _ (sub_pos.mpr cutoff_range.2).ne',
    ← mul_assoc (1-cutoff) _ x,mul_add (1-cutoff) 1,mul_div_cancel₀ _
      (sub_pos.mpr cutoff_range.2).ne']
  linarith only [h]

end W

variable {t : Tariff} {f : Fees t} (g : Tuning f) (e : Ledger)
  {Z : Type} [Fintype Z] (p : Draw Z)
  {w l m d a b : Z → ℝ} {Lp Dp La Da : ℝ}

include g in
/-- The common Z includes the independent opposite line used as an intermediate readout. No such
line must be sent on the A test (sec:direct). -/
theorem Tuning.last_mean (hl : 0 ≤ Lp) (hd : 0 ≤ Dp) (ha : 0 ≤ La) (hv : 0 ≤ Da)
    (hp : e.P = t.k*Lp+Dp) (he : e.A = t.k*La+Da)
    (hw : ∀ z, 0 ≤ w z) (hn : ∀ z, 0 ≤ l z ∧ 0 ≤ m z ∧ 0 ≤ d z ∧ 0 ≤ a z ∧ 0 ≤ b z)
    (hc : (1-W.cutoff)*√(p.E l) ≤ √2*W.lineCut*√((1+1/(f.tp-1))*Lp+f.TP*Dp)+
      W.cutoff*((1+W.centerDrift t)*e.radius (t:=t)))
    (hm : p.E m ≤ (1+1/(f.tp-1))*Lp+f.TP*Dp)
    (hd' : p.E d ≤ (628/1000)/(1-W.s₀)*Dp)
    (ha' : p.E a ≤ f.g*f.TA*La+max (628/1000) (f.TA/2)*Da)
    (hb : p.E b ≤ 1256/1000*Da)
    (h : ∀ z, √(w z) ≤ √(l z)+√(m z)+(1/2+1/√2)*√(d z)+√(a z)+√(b z)/2) :
    p.E w ≤ (e.last t)^2 := by
  have hl₁ := Draw.Pays.root p fun z => (hn z).1
  have hm₁ := (Draw.Pays.root p fun z => (hn z).2.1).cost (sqrt_le_sqrt hm)
  have hd₁ := ((Draw.Pays.root p fun z => (hn z).2.2.1).scale
    (by positivity : (0:ℝ) ≤ 1/2+1/√2)).cost (W.drift_le hd')
  have ha₁ := (Draw.Pays.root p fun z => (hn z).2.2.2.1).cost (sqrt_le_sqrt ha')
  have hb₁ := ((Draw.Pays.root p fun z => (hn z).2.2.2.2).divide
    (by norm_num : (0:ℝ) ≤ 2)).cost (W.move_half hb)
  have hu := (((((hl₁.add hm₁).cost (W.cutoff_le hc)).add hd₁).add ha₁).add hb₁).covers hw h
  exact (sqrt_le_iff.mp (hu.trans (by
    simpa only [add_assoc] using g.last_cost e hl hd ha hv hp he))).2

#print axioms W.cutoff_le
#print axioms Tuning.last_mean
end MIPStar.GapFormal.ScalePrice
