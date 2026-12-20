import Connes.GapFormal.TiltInterior
import Connes.GapFormal.TiltExterior

/-! Dinur/paper/costweighted.tex eq:tilt, with the midpoint
displacement of costmoving.tex eq:displace retained explicitly. -/
noncomputable section
namespace MIPStar.GapFormal.Moving
open Signal Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Image Matrix Finset
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

variable {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι]
  {p : Draw X} {q : Draw Y} {μ : Draw (X × Y)} {s σ t k c : ℝ}
  {L : Family p ι} {R : Family q ι}

variable [DecidableEq ι] {Z : X → Y → ι → ℂ} {a b C : ι → ℂ}

/-- Combined motion multiplier with the displacement and regularization errors (eq:tilt). -/
def tiltedH (t k c s σ : ℝ) :=
  k+2*(t*s*(1+c)+k*(s^2/σ))/(1-s)

namespace Shift
variable (h : Shift t s σ) (op : Opposite L R) (w : Coupled p q μ s)
    (hz : ∀ x y, joint L R x y *ᵥ Z x y = Z x y)
include h op w hz

/-- Pay the exterior correction using the leakage and the correlation-dependent variance term
(eq:tilt). -/
lemma exterior (ha : smooth σ L.M *ᵥ a = p.mean L.U)
    (hb : smooth σ R.M *ᵥ b = q.mean R.U) :
    ip (p.mean L.U) (a-smooth σ R.M *ᵥ a)+ip (q.mean R.U) (b-smooth σ L.M *ᵥ b) ≤
      d L R μ Z - dIn L R μ Z + s^2/σ*total L R := by
  have hl := op.tilt_leakage w h.positive h.shift a ha
  have hr := op.symm.tilt_leakage w.swap h.positive h.shift b hb
  rw [Draw.map_E] at hr
  have e := μ.cong fun z => op.exterior_eq (hz z.1 z.2)
  rw [μ.sub,μ.add] at e
  unfold d dIn
  simp only [Prod.fst_swap,Prod.snd_swap] at hr
  linarith only [hl,hr,e,mul_le_mul_of_nonneg_left (var_bound L R)
    (div_nonneg (sq_nonneg s) h.shift.le)]

/-- Local price with a common shift in the two compressed actions (eq:tilt). -/
theorem motion (hk : 0 ≤ k) (hc : 0 ≤ c)
    (ha : smooth σ L.M *ᵥ a = p.mean L.U) (hb : smooth σ R.M *ᵥ b = q.mean R.U)
    (he : Feasible (smooth σ L.M) (smooth σ R.M) t k c (p.mean L.U) (q.mean R.U) a b C) :
    bill L R μ Z t C ≤ tiltedH t k c s σ*d L R μ Z+(t-k)*dIn L R μ Z ∧
      N₂ (C-center L R) ≤ c*(total L R/2) := by
  have ht := (zero_lt_one.trans h.slope).le
  have h₀ := μ.mono fun z => op.pointwise (hz z.1 z.2) C ht
  rw [μ.add,μ.add,μ.scale,μ.scale] at h₀
  have h₁ := mul_le_mul_of_nonneg_left (h.exterior op w hz ha hb) hk
  have h₂ := h.interior op w C
  have h₃ := (displacement L R hc h.shift.le ha hb he).1
  have h₄ := mul_le_mul_of_nonneg_left h₃ (mul_nonneg ht h.positive.le)
  have h₅ : (t*s*(1+c)+k*(s^2/σ))*total L R ≤
      2*(t*s*(1+c)+k*(s^2/σ))/(1-s)*d L R μ Z := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr h.less)]
    have hs := h.positive
    have hu := h.shift
    unfold d
    linarith only [mul_le_mul_of_nonneg_left (covered L R w hs.le Z)
      (show 0 ≤ t*s*(1+c)+k*(s^2/σ) by positivity)]
  constructor
  · unfold bill tiltedH dIn
    unfold dIn at h₁
    linarith only [h₀,h₁,h₂,h₄,h₅,he.1]
  · rw [spread_eq] at h₃
    linarith only [h₃]

end Shift
#print axioms Shift.exterior
#print axioms Shift.motion
end MIPStar.GapFormal.Moving
