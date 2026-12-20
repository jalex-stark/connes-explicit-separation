import Connes.GapFormal.Data
import Connes.GapFormal.TerminalMath

/-! Dinur/paper/segment.tex, eq:terminal-power. Apply the two simultaneous
path estimates to the same four extra tests in the extracted distribution. -/
noncomputable section
namespace MIPStar.GapFormal.Affine
open MIPStar.Connes.Dinur BridgeJoin BridgePath Real
open scoped Classical
set_option maxHeartbeats 1800000

variable {X Y A B U V : Type} [Fintype A] [Fintype B] [Fintype U] [Fintype V]
    {m K n : ℕ} [NeZero K] {s v : ℝ} {c : Rates}
    {a : X → ℝ} {b : Y → ℝ} {d : X → Y → ℝ} {bad extra : X → Y → A → B → Bool}

/-- Terminal inequality for every positive score. The actual value bound will eliminate the
intermediate mass p using s ≤ p ≤ 1 (eq:terminal-power). -/
theorem terminal_score (W : Family m K n) (hn : 0 < n) (R : Roles X Y (Labels K))
    (fit : Fits R c a b d) (l : A → Pair m) (r : B → Pair m)
    (G : Game (Bits m) (Bits m) U V) (hval : G.qValue ≤ v)
    (law : ∀ x y, G.μ x y = unif x * unif y) (hv : 0 ≤ v) (hu : v < 1)
    (agree : Agrees (W.charts.geometry.sample (gridOf l r)) (R.tests bad))
    (data : DataChecks G l r (extra R.r₁ R.c₁) (extra R.r₁ R.c₂)
      (extra R.r₂ R.c₁) (extra R.r₂ R.c₂))
    (h : Guarantee A B a b d bad extra s) (hs₀ : 0 < s) :
    ∃ p : ℝ, s ≤ p ∧ p ≤ 1 ∧ √s ≤ √p*√v + c.endPrice (bias K n) v * √(1-p) := by
  obtain ⟨ι,κ,_,_,_,_,p,u,⟨S⟩,hs,hp,hf,he⟩ := h
  have ht := hs₀.trans_le hs
  have hb : bias K n < 1 := by
    simpa only [Source.beta, Fintype.card_fin, bias] using Source.beta_lt_one (Fin K) hn
  have cubes := R.uniform S ht hp fit hf W.charts.geometry hn W.good agree
  simp only [Source.beta, Fintype.card_fin] at cubes
  have obs := four_events l r G hval law hv hu data (R.board S) S.unit (S.unit_sq ht)
  have move (x y) (hx : a x = c.t) (hy : b y = c.b) :
      √s ≤ √(p * event S.unit (S.P x) (S.Q y) (extra x y)) + c.step*√(1-p) := by
    have h₁ := (Real.sqrt_le_sqrt (he x y)).trans (S.additional hp x y (extra x y))
    rwa [S.unit_eval ht, hx, hy] at h₁
  refine ⟨p,hs,hp,terminal_price c ht hu hb cubes.1 cubes.2 ?_⟩
  exact four_average ht.le (move _ _ fit.a1 fit.b2) (move _ _ fit.a2 fit.b1)
    (move _ _ fit.a1 fit.b1) (move _ _ fit.a2 fit.b2) obs

/-- Uniform upper estimate taken before the supremum (eq:terminal-power). -/
theorem terminal_cap {p v C s : ℝ} (hs : 0 < s) (hsv : s ≤ p) (hp : p ≤ 1)
    (hv : 0 ≤ v) (hc : C ≤ 0.964607) (hu : v ≤ 0.000317)
    (h : √s ≤ √p*√v + C * √(1-p)) : s < 0.495 := by
  have hr := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hp) (Real.sqrt_nonneg v)
  rw [Real.sqrt_one,one_mul] at hr
  have h₁ := h.trans (add_le_add hr (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)))
  apply Inspection.end_binary (x:=√(1-p)) (a:=√v)
  · rw [Real.sq_sqrt (sub_nonneg.mpr hp)]
    linarith only [hsv]
  · rwa [Real.sq_sqrt hv]
  · exact (Real.sqrt_nonneg _).trans h₁
  · exact (Real.sq_sqrt hs.le).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) h₁ 2)

#print axioms terminal_score
#print axioms terminal_cap
end MIPStar.GapFormal.Affine
