import Connes.GapFormal.CurveMix

/-! Dinur/paper/costmoving.tex and costdirections.tex. Conditional
independence given a point gives the full variance contraction in P. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Curve
open Signal Wire Connes.Dinur BridgeFourier Finset Module
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]

/-- Bound twice the absolute covariance using a tunable pair of reciprocal weights (sec:moving). -/
lemma young {X : Type} [Fintype X] (p : Draw X) (f g : X → ℝ) {a : ℝ} (ha : 0 < a) :
    2*|p.E (fun i => f i*g i)-p.E f*p.E g| ≤
      a*Moving.variance p f+a⁻¹*Moving.variance p g := by
  apply le_of_mul_le_mul_left _ ha
  rw [mul_add,← mul_assoc a a⁻¹,mul_inv_cancel₀ ha.ne',one_mul]
  have h := variance_pos p (fun i => a*f i+g i)
  have k := variance_pos p (fun i => a*f i-g i)
  simp only [Moving.variance,add_sq,sub_sq,mul_pow,show ∀ x y : ℝ,
    2*(a*x)*y = (2*a)*(x*y) from fun x y => by ring,
    p.add,p.sub,p.scale] at h k
  unfold Moving.variance
  rcases le_total 0 (p.E (fun i => f i*g i)-p.E f*p.E g) with hl|hl
  · rw [abs_of_nonneg hl]
    linarith only [k]
  · rw [abs_of_nonpos hl]
    linarith only [h]

variable [Fintype F] [CharP F 2] (c : Chart F)
variable {X Y : Type} (e : Protocol X Y F)

/-- The two lines through a uniform point satisfy the required marginal and correlation laws
(sec:moving). -/
theorem P (q : Fintype.card F = 2^18) (h : e.lines = through c) :
    Moving.Coupled e.usual e.usual e.together W.s₀ := by
  constructor
  · intro f
    simp only [Protocol.together,Protocol.usual,Draw.bind_E,Draw.product_E,Draw.const]
  · intro f
    simp only [Protocol.together,Protocol.usual,Draw.bind_E,Draw.product_E,Draw.const]
  · intro f g a ha
    simp only [Protocol.together,Protocol.usual,h,Draw.bind_E,Draw.product_E,Draw.scale,
      Draw.scale']
    have k := young (Draw.uniform (Point F)) (atPoint c f) (atPoint c g) ha
    have m := marginal c
    have mf := congrArg (fun p => Draw.E p f) m
    have mg := congrArg (fun p => Draw.E p g) m
    dsimp only at mf mg
    rw [Draw.bind_E] at mf mg
    rw [m]
    unfold atPoint at k
    rw [mf,mg] at k ⊢
    refine k.trans ((add_le_add (mul_le_mul_of_nonneg_left (line_bound c q f) ha.le)
      (mul_le_mul_of_nonneg_left (line_bound c q g) (inv_pos.mpr ha).le)).trans ?_)
    exact le_of_eq (by ring)

#print axioms young
#print axioms P
end MIPStar.GapFormal.ScalePrice.Curve
