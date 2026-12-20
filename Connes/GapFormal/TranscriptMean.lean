import Connes.GapFormal.PrefixGame

/-! Dinur/paper/costdirect.tex eq:Efull. Average the full transcript
over any mixture of prompts, with one uniform hidden inspection. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Real Finset
set_option maxHeartbeats 900000

/-- Unnormalized event probabilities at the same full prompt (eq:Efull). -/
structure PathMass (n : ℕ) where
  bad : Fin (n+1) → ℝ
  edge : Fin n → ℝ
  bad_nn : ∀ j, 0 ≤ bad j
  edge_nn : ∀ j, 0 ≤ edge j
  cover : ∀ i, bad i ≤ bad (Fin.last n)+∑ j, edge j

namespace PathMass
variable {n : ℕ} {Z : Type} [Fintype Z]

/-- Claim and correction masses measured on the actual joint matrix (eq:Efull). -/
def measured {L G F ι κ : Type} [Fintype L] [Fintype G] [DecidableEq F]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (ok : G → Bool) (w : Fin (n+1) → L → F) (y : Fin (n+1) → G → F)
    (D : Connes.Dinur.Bridge.Projectors L κ) (K : Connes.Dinur.Bridge.Projectors G ι)
    (Y : Matrix κ ι ℂ) : PathMass n where
  bad i := HS.mass D K Y (HS.fails ok (w i) (y i))
  edge j := HS.mass D K Y (HS.correction ok w y j)
  bad_nn _ := HS.mass_nn _ _ _ _
  edge_nn _ := HS.mass_nn _ _ _ _
  cover := HS.cover ok w y D K Y

/-- Average path masses over the prompt draw while preserving the covering inequality (eq:Efull). -/
def average (p : Draw Z) (u : Z → PathMass n) : PathMass n where
  bad i := p.E fun z => (u z).bad i
  edge j := p.E fun z => (u z).edge j
  bad_nn _ := p.nn fun z => (u z).bad_nn _
  edge_nn _ := p.nn fun z => (u z).edge_nn _
  cover i := by
    have h := p.mono fun z => (u z).cover i
    rwa [p.add,p.sum] at h

variable (d : PathMass 18)

/-- Probability mass of the final incorrect claim (eq:Efull). -/
def finalMass := d.bad (Fin.last 18)
/-- Total mass of corrections along the transcript (eq:Efull). -/
def edges := ∑ j, d.edge j
/-- Root bound covering the error at every claim (eq:Efull). -/
def radius := √(d.finalMass+d.edges)
/-- Average incoming error at a uniformly sampled stage (eq:Efull). -/
def inCost := (Draw.uniform (Fin 18)).E fun j => d.bad j.castSucc
/-- Average correction mass at a uniformly sampled stage (eq:Efull). -/
def turnCost := (Draw.uniform (Fin 18)).E d.edge

/-- Total correction mass is nonnegative (eq:Efull). -/
lemma edges_nn : 0 ≤ d.edges := sum_nonneg fun _ _ => d.edge_nn _
/-- Final error mass is nonnegative (eq:Efull). -/
lemma last_nn : 0 ≤ d.finalMass := d.bad_nn _

/-- Eighteen times the uniform correction cost counts all edges (eq:Efull). -/
lemma turns : 18*d.turnCost=d.edges := by
  rw [turnCost,Draw.E,Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [Draw.uniform,Fintype.card_fin,Nat.cast_ofNat]
  ring

/-- The square of the radius bounds any one claim's error (eq:Efull). -/
theorem covered (i : Fin 19) : d.bad i ≤ d.radius^2 := by
  rw [radius,sq_sqrt (add_nonneg d.last_nn d.edges_nn)]
  exact d.cover i

/-- The same squared radius bounds the average incoming error (eq:Efull). -/
theorem incoming : d.inCost ≤ d.radius^2 := by
  have h := (Draw.uniform (Fin 18)).mono fun j => d.covered j.castSucc
  rwa [Draw.const] at h

variable {t : Tariff} {f : Fees t} (g : Tuning f) (e : Ledger)

include g in
/-- Margin at each prior claim and the two exact requirements for the final tariff. The
conditional stage estimate is `Collision.prefix_estimate` (eq:Efull). -/
theorem transcript (p : Draw Z) (x y b : Z → ℝ)
    (hx : ∀ z, 0 ≤ x z) (hy : ∀ z, 0 ≤ y z)
    (he : p.E x = e.C) (hi : p.E y = d.inCost) (hb : p.E b = d.turnCost)
    (hl : d.finalMass ≤ (e.last t)^2)
    (h : ∀ z, √(b z) ≤ W.stageFee f.TK*√(x z)+√W.rootError*√(y z)) :
    e.Transcript t d.radius (√d.edges) := by
  refine ⟨sqrt_nonneg _,sqrt_nonneg _,?_,?_⟩
  · rw [radius,sq_sqrt (add_nonneg d.last_nn d.edges_nn),sq_sqrt d.edges_nn]
    exact add_le_add_left hl _
  · have h₁ := g.stage_mean p (show 0 ≤ d.radius from sqrt_nonneg _) hx hy
      (hi.trans_le d.incoming) h
    rwa [he,hb,d.turns] at h₁

end PathMass
#print axioms PathMass.measured
#print axioms PathMass.covered
#print axioms PathMass.transcript
end MIPStar.GapFormal.ScalePrice
