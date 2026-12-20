import Connes.GapFormal.LastMean

/-! Dinur/paper/costdirect.tex, local variance and midpoint motion.
Charge the actual separation of the two prompt vectors. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

open Real

variable {X Y : Type} [Fintype X] [Fintype Y] {ι κ : Type} [Fintype ι] [Fintype κ]
  {p : Draw X} {q : Draw Y} {μ : Draw (X × Y)} {s c : ℝ}
  (u : X → ι → ℂ) (v : Y → ι → ℂ)

/-- The coupled mean squared difference controls variation about the midpoint (sec:direct). -/
lemma midpoint_var (h : Coupled p q μ s) (hs : 0 ≤ s) :
    (1-s)*2*p.variation q u v (p.center q u v) ≤
    μ.E (fun z => N₂ (u z.1-v z.2)) := by
  have e := h.ip_upper u v
  have h₁ : 2*p.variation q u v (p.center q u v) =
      var p u+var q v + N₂ (p.mean u-q.mean v)/2 := by
    have ht := p.center_eq q u v
    rw [Draw.center,sq_scale,sq_plus] at ht
    rw [Draw.center,var,var,sq_sub]
    linarith only [ht]
  rw [mul_assoc,h₁]
  have he := mul_nonneg hs (sq_nonnegative (p.mean u-q.mean v))
  have he' := sq_nonnegative (p.mean u-q.mean v)
  rw [sq_sub] at he he'
  simp only [sq_sub,μ.sub,μ.add,μ.scale,h.left (fun x => N₂ (u x)),
    h.right (fun y => N₂ (v y))]
  unfold var at e ⊢
  linarith only [e,he,he']

/-- Translate the variation by the squared change of center (sec:direct). -/
theorem change_center (p : Draw X) (q : Draw Y) (C : ι → ℂ) :
    p.variation q u v C = p.variation q u v (p.center q u v)+N₂ (p.center q u v-C) := by
  rw [p.polarize,p.polarize q u v (p.center q u v),sub_self]
  simp [BridgeJoin.sq]

/-- A bounded center shift multiplies the midpoint spread by at most one plus its allowance
(sec:direct). -/
theorem keep_center (p : Draw X) (q : Draw Y) {C : ι → ℂ}
    (h : N₂ (C-p.center q u v) ≤ c*p.variation q u v (p.center q u v)) :
    p.variation q u v C ≤ (1+c)*p.variation q u v (p.center q u v) := by
  rw [change_center u v p q C,Stack.flip_sub]
  linarith only [h]

variable {A B J : Type} [Fintype A] [Fintype B] [Nonempty X] [Nonempty Y]
  [DecidableEq ι] [DecidableEq κ] {G : Game X Y A B} {price : J → Penalty}
  (S : Exposure G price ι κ)

/-- Charge midpoint drift to the separation cost with the correlation divisor (sec:direct). -/
theorem local_drift (hc : separationPrice ∈ Set.range price)
    (h : Coupled p q μ s) (hs : 0 ≤ s) (hs' : s < 1) :
    p.variation q S.u S.v (p.center q S.u S.v) ≤
      (628/1000)/(1-s)*E₂ μ S.D := by
  have e := (midpoint_var S.u S.v h hs).trans (μ.mono fun z => S.separation hc z.1 z.2)
  rw [μ.scale] at e
  rw [div_mul_eq_mul_div,E₂,le_div_iff₀ (sub_pos.mpr hs')]
  linarith only [e]

#print axioms midpoint_var
#print axioms keep_center
#print axioms local_drift
end MIPStar.GapFormal.ScalePrice
