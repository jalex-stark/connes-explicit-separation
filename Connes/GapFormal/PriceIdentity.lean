import Connes.GapFormal.IndependentMass

/-! Dinur/paper/costrest.tex eq:inspect. Rewrite the signed price as the
shifted mean square minus the actual losses on the five active tests. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Menu
open Signal Connes.Dinur Connes.Dinur.Transfer Finset
set_option maxHeartbeats 1100000

variable {X D : Type} [Fintype X] [Fintype D] (m : Menu X)
  (V : X → X → D → D → Bool) (s : X → Style) {q : ℝ} (r : Rates) (p : Price)

/-- Active losses have unnormalized role weights (eq:inspect). -/
def activeLoss (f : X → X → ℝ) := ∑ z : X × X, m.act z * f z.1 z.2

/-- Expand the active rejection mass into the five measured role losses (eq:inspect). -/
theorem activeLoss_eq (f : X → X → ℝ) :
    let l := fun z : X × X => f z.1 z.2
    m.activeLoss f =
      W.P*(fair m.P).E l + W.J*(fair m.J).E l + W.A*(fair m.A).E l +
        W.C*(fair m.C).E l + W.B*(fair m.B).E l := by
  simp only [activeLoss,act,Draw.E,add_mul,mul_assoc,sum_add_distrib,Finset.mul_sum]

omit [Fintype D] in
/-- At each visible outcome subtract the active failure price from the tilted gap payment
(eq:inspect). -/
lemma price_at (hp : 0 < q) (z : X × X) (u v : D) :
    m.raw q z * charge (m.physical V) m.active q r p (m.tilt s q) z.1 z.2 u v =
      r.gap*(m.raw q z*W.mid q (s z.1) (s z.2)) -
        p.h*(q*m.act z)*(if V z.1 z.2 u v then 0 else 1) := by
  have h : m.probSkip q z ≠ 0 := (Coin.skip_pos hp (m.active.bounds z.1 z.2)).ne'
  rw [← m.after_skip q z,charge,mul_assoc]
  change m.raw 1 z * (m.probSkip q z * ((_ -
    p.h*((if V z.1 z.2 u v then 0 else m.active.prob z.1 z.2)*q))/m.probSkip q z)) = _
  rw [mul_div_cancel₀ _ h,← m.activated z]
  unfold tilt
  split <;> ring

/-- The weighted law of the price is exact on every real answer table, without a normalization
condition or a positivity assumption (eq:inspect). -/
theorem price_eq (hq : 0 ≤ q) (hp : 0 < q) (f : X → X → D → D → ℝ) :
    W.U q * avg (m.game V q hq) (fun x y => ∑ u, ∑ v,
      charge (m.physical V) m.active q r p (m.tilt s q) x y u v*f x y u v) =
    r.gap*m.integrate q (fun z => W.mid q (s z.1) (s z.2)*∑ u, ∑ v, f z.1 z.2 u v) -
      p.h*(q*m.activeLoss (fun x y => ∑ u, ∑ v, if V x y u v then 0 else f x y u v)) := by
  rw [← avg_eq]
  unfold integrate activeLoss
  simp only [Finset.mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun z _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  dsimp only
  rw [← mul_assoc,m.price_at V s r p hp]
  split <;> ring

#print axioms activeLoss_eq
#print axioms price_eq
end MIPStar.GapFormal.ScalePrice.Menu
