import Connes.GapFormal.Spread

/-! Dinur/paper/costmoving.tex, eq:moving. Sum the interior and exterior
estimates over the conditional distribution using the same center. -/
noncomputable section
namespace MIPStar.GapFormal.Moving
open Signal Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Image Matrix Finset
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1100000

variable {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι] [DecidableEq ι]
  {p : Draw X} {q : Draw Y} {s t k c : ℝ}
  (L : Family p ι) (R : Family q ι) (μ : Draw (X × Y)) (Z : X → Y → ι → ℂ)

/-- Full charge at the given coupling (eq:moving). -/
def d := μ.E fun z => whole L R z.1 z.2 (Z z.1 z.2)

/-- Inside charge (eq:moving). -/
def dIn := μ.E fun z => inside L R z.1 z.2 (Z z.1 z.2)

/-- The weighted norm used to transfer a losing event (eq:moving). -/
def bill (t : ℝ) (C : ι → ℂ) :=
  μ.E fun z => weight t (joint L R z.1 z.2) (Z z.1 z.2-C)

variable {L R μ Z} {a b C : ι → ℂ}

namespace Opposite
variable (h : Opposite L R) (w : Coupled p q μ s)
    (hz : ∀ x y, joint L R x y *ᵥ Z x y = Z x y)
include h w hz

/-- Sum both exterior estimates and charge the correlation correction to the midpoint spread
(eq:moving). -/
lemma leak_sum (hs : 0 ≤ s) (ha : smooth s L.M *ᵥ a = p.mean L.U)
    (hb : smooth s R.M *ᵥ b = q.mean R.U) :
    ip (p.mean L.U) (a-smooth s R.M *ᵥ a)+ip (q.mean R.U) (b-smooth s L.M *ᵥ b) ≤
      d L R μ Z - dIn L R μ Z + 9/4*s*total L R := by
  have hl := h.leakage w hs a ha
  have hr := h.symm.leakage w.swap hs b hb
  rw [Draw.map_E] at hr
  have e := μ.cong fun z => h.exterior_eq (hz z.1 z.2)
  rw [μ.sub,μ.add] at e
  unfold d dIn
  simp only [Prod.fst_swap,Prod.snd_swap] at hr
  linarith only [hl,hr,e,mul_le_mul_of_nonneg_left (var_bound L R)
    (show 0 ≤ 9/4*s by positivity)]

/-- Before rounding the coefficient of the correlation loss (eq:moving). -/
lemma aggregate (hs : 0 < s) (hu : s ≤ 1) (ht : 0 ≤ t) (hk : 0 ≤ k)
    (ha : smooth s L.M *ᵥ a = p.mean L.U) (hb : smooth s R.M *ᵥ b = q.mean R.U)
    (he : Feasible (smooth s L.M) (smooth s R.M) t k c (p.mean L.U) (q.mean R.U) a b C) :
    bill L R μ Z t C ≤
      k*d L R μ Z+(t-k)*dIn L R μ Z +
      (t*(3+s)+3/2)*s*spread L R C + (9*k/4)*s*total L R := by
  have u := μ.mono fun z => h.pointwise (hz z.1 z.2) C ht
  rw [μ.add,μ.add,μ.scale,μ.scale] at u
  have le₁ := mul_le_mul_of_nonneg_left (h.leak_sum w hz hs.le ha hb) hk
  have le₂ := mul_le_mul_of_nonneg_left (w.cross_error L R hs C) ht
  have le₃ := h.outside_error w hs.le hu C
  unfold bill dIn spread
  unfold dIn at le₁
  linarith only [u,le₁,le₂,le₃,he.1]

end Opposite

/-- The coefficient multiplying the unprojected displacement (eq:moving). -/
def H (t k c s : ℝ) := k+14*(1+c)*t*s/(1-s)

/-- Collect displacement and information terms at the stated scalar coefficients (eq:moving). -/
private lemma collect {u v D I B : ℝ}
    (hs : 0 < s) (hu : s ≤ 1/32) (ht : 1 ≤ t) (hk : 0 ≤ k) (hkt : k ≤ t) (hc : 0 ≤ c)
    (ha : B ≤ k*D+(t-k)*I + (t*(3+s)+3/2)*s*v+(9*k/4)*s*u)
    (hb : v ≤ (1+c)*u) (hd : (1-s)*u ≤ 2*D) (hn : 0 ≤ u) :
    B ≤ H t k c s*D+(t-k)*I := by
  have ht' : 0 ≤ t := by linarith
  have he : t*(3+s)+3/2+9*k/4 ≤ 7*t := by
    linarith only [ht,hkt,mul_le_mul_of_nonneg_left hu ht']
  have h₁ := mul_le_mul_of_nonneg_left hb (show 0 ≤ (t*(3+s)+3/2)*s by positivity)
  have h₂ := mul_le_mul_of_nonneg_right he (show 0 ≤ s*(1+c)*u by positivity)
  have h₃ : 7*t*(s*(1+c)*u) ≤ 14*(1+c)*t*s/(1-s)*D := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith : 0 < 1-s)]
    linarith only [mul_le_mul_of_nonneg_left hd (show 0 ≤ 7*t*s*(1+c) by positivity)]
  unfold H
  linarith only [ha,h₁,h₂,h₃,show 0 ≤ k*c*s*u by positivity]

/-- Both vector estimates at once. No regularity of Z is needed beyond support on the joint image
(eq:moving). -/
theorem Opposite.motion (h : Opposite L R) (w : Coupled p q μ s)
    (hz : ∀ x y, joint L R x y *ᵥ Z x y = Z x y)
    (hs : 0 < s) (hu : s ≤ 1/32) (ht : 1 ≤ t) (hk : 0 ≤ k) (hkt : k ≤ t) (hc : 0 ≤ c)
    (ha : smooth s L.M *ᵥ a = p.mean L.U) (hb : smooth s R.M *ᵥ b = q.mean R.U)
    (he : Feasible (smooth s L.M) (smooth s R.M) t k c (p.mean L.U) (q.mean R.U) a b C) :
    bill L R μ Z t C ≤ H t k c s*d L R μ Z+(t-k)*dIn L R μ Z ∧
      ∀ ξ, N₂ (C-ξ) ≤ (1+c)*(spread L R ξ/2) := by
  obtain ⟨u,v⟩ := displacement L R hc hs.le ha hb he
  exact ⟨collect hs hu ht hk hkt hc
    (h.aggregate w hz hs (by linarith) (by linarith) hk ha hb he)
    u (covered L R w hs.le Z) (total_nn L R),v⟩

#print axioms Opposite.leak_sum
#print axioms Opposite.motion
end MIPStar.GapFormal.Moving
