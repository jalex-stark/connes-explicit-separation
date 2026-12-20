import Connes.GapFormal.Segment
import Connes.Dinur.BridgePath.Family
import Connes.Dinur.BridgeHybrid.Bound
import Connes.Dinur.BridgeClosed.Matching
import Connes.Dinur.BridgeClosed.Scalar

/-! Dinur/paper/segment.tex, eq:closed-power. Both the hybrid estimate and
the normalized chord use the same reference state extracted from the play. -/
noncomputable section
namespace MIPStar.GapFormal.Affine
open MIPStar.Connes.Dinur BridgeJoin BridgePath BridgeHybrid BridgeClosed
open scoped Classical
set_option maxHeartbeats 1500000

/-- The two exceptional hybrid edges and the consistency cell have the same upper bound as
ordinary edges (eq:closed-power). -/
structure ClosedFits {X Y L : Type} (R : Roles X Y L) (x4 : X) (y4 : Y) (c : Rates)
    (a : X → ℝ) (b : Y → ℝ) (d : X → Y → ℝ) : Prop extends Fits R c a b d where
  h44 : cost (a x4) (b y4) (d x4 y4) ≤ c.ordinary
  h41 : cost (a x4) (b R.c₁) (d x4 R.c₁) ≤ c.ordinary
  h24 : cost (a R.r₂) (b y4) (d R.r₂ y4) ≤ c.ordinary

/-- All four path costs give a nonnegative chord price (eq:closed-power). -/
theorem Rates.chord_nn (c : Rates) : 0 ≤ c.chord := by
  unfold Rates.chord chordPrice Rates.ordinary Rates.corner Rates.mid Rates.special cost
  positivity

variable {X Y A B U V C : Type} [Fintype A] [Fintype B] [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] [DecidableEq C]
    {w m K n : ℕ} [NeZero K] {s v : ℝ} {c : Rates}
    {a : X → ℝ} {b : Y → ℝ} {d : X → Y → ℝ} {bad extra : X → Y → A → B → Bool}

/-- Closed square bound for the real affine guarantee, using only the comparison checks, the role
prices, the old game and the given binary family (eq:closed-power). -/
theorem closed_score (W : Family w K n) (hn : 0 < n) (R : Roles X Y (Labels K))
    (x4 : X) (y4 : Y) (fit : ClosedFits R x4 y4 c a b d)
    (D : Closed A B (Bits m) (Bits m) U V (Bits w) (Bits w) C)
    (G : Game (Bits m) (Bits m) U V) (grid : BinaryGrid w K A B)
    (matchG : Matches D G grid (dot w)) (hval : G.qValue ≤ v) (hv : v < 1)
    (agree : Agrees (W.charts.geometry.sample grid) (R.tests bad))
    (checks : D.hybrid.Checks (bad R.r₁ R.c₁) (bad R.r₂ R.c₂)
      (bad x4 R.c₁) (bad R.r₂ y4) (bad x4 y4))
    (h : Guarantee A B a b d bad extra s) :
    s ≤ (c.closedPrice (bias K n))^2 / (1-v + (c.closedPrice (bias K n))^2) := by
  obtain ⟨ι,κ,_,_,_,_,p,u,⟨S⟩,hs,hp,hf,_⟩ := h
  have hp₀ := (sq_nonnegative _).trans_eq S.ref
  have h11 : cost (a R.r₁) (b R.c₁) (d R.r₁ R.c₁) ≤ c.ordinary := by
    rw [fit.a1,fit.b1,fit.d11]; exact le_rfl
  have h22 : cost (a R.r₂) (b R.c₂) (d R.r₂ R.c₂) ≤ c.ordinary := by
    rw [fit.a2,fit.b2,fit.d22]; exact le_rfl
  have hb : bias K n < 1 := by
    simpa only [Source.beta, Fintype.card_fin, bias] using Source.beta_lt_one (Fin K) hn
  apply score_bound hs hp₀ hp hv
  intro hp'
  have cross := matchG.unit_cross (R.board S) hval hv.le S.unit (S.unit_sq hp')
  have hl := transfer_unit_cap S R.r₁ R.r₂ x4 R.c₁ R.c₂ y4 D.hybrid hp' hp hf checks
    fit.h44 fit.h41 h11 fit.h24 h22
  have cube := (R.uniform S hp' hp fit.toFits hf W.charts.geometry hn W.good agree).1
  simp only [Source.beta, Fintype.card_fin] at cube
  exact charge_of_cross hp' hp hb c.chord_nn cross hl cube

#print axioms Rates.chord_nn
#print axioms closed_score
end MIPStar.GapFormal.Affine
