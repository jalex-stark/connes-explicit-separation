import Connes.GapFormal.SlotVariance

/-! Dinur/paper/costprices.tex. The joint line and batch law and
its two marginals. The batch includes a visible independent key. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Curve
open Signal Wire Connes.Dinur BridgeFourier Finset Module
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]

variable [Fintype F] (s : Fin 12 ↪ F) (p : Draw BatchKey)


variable (c : Chart F) {X Y : Type} (e : Protocol X Y F)

/-- Sampling a slot and incident line gives the uniform line marginal (sec:prices). -/
lemma avg_line (f : Line F → ℝ) :
    (bunch F p).E (sampled s (atPoint c f)) = (Draw.uniform (Line F)).E f := by
  rw [sampled_E]
  have m := congrArg (fun w => Draw.E w f) (marginal c)
  dsimp only at m
  rw [Draw.bind_E] at m
  exact m

/-- Combine the slot variance reduction with contraction by the incident line law (sec:prices). -/
lemma var_line [CharP F 2] (q : Fintype.card F = 2^18) (f : Line F → ℝ) :
    Moving.variance (bunch F p) (sampled s (atPoint c f)) ≤
    W.sj^2*Moving.variance (Draw.uniform (Line F)) f := by
  rw [sampled_var,W.sj,Real.sq_sqrt (by norm_num [W.s₀])]
  linarith only [line_bound c q f]

/-- Rebalance reciprocal variance weights across a square-root contraction (sec:prices). -/
lemma transfer {u v a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    a/r*(r^2*u)+(a/r)⁻¹*v = r*(a*u+a⁻¹*v) := by
  field_simp

/-- The line and batch test has its prescribed marginals and mixed correlation bound
(sec:prices). -/
theorem J [CharP F 2] (q : Fintype.card F = 2^18) (h : e.lines = through c)
    (hb : e.batches = bunch F p) (hs : e.atSlot = member s) :
    Moving.Coupled e.usual e.batches e.packed W.sj := by
  rw [Protocol.usual,h,marginal,Protocol.packed,h,hb,hs]
  constructor
  · intro f
    simp only [Draw.bind_E,Draw.product_E,Draw.map_E]
    exact avg_line s p c f
  · intro g
    simp only [Draw.bind_E,Draw.product_E,Draw.map_E,Draw.const]
  · intro f g a ha
    simp only [Draw.bind_E,Draw.product_E,Draw.map_E,Draw.scale']
    have hp := div_pos ha W.sj_pos
    have k := young (bunch F p) (sampled s (atPoint c f)) g hp
    rw [avg_line] at k
    refine k.trans ?_
    exact (add_le_add_left (mul_le_mul_of_nonneg_left (var_line s p c q f) hp.le) _).trans
      (le_of_eq (transfer ha W.sj_pos))

#print axioms avg_line
#print axioms var_line
#print axioms J
end MIPStar.GapFormal.ScalePrice.Curve
