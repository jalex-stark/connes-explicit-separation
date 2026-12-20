import Connes.GapFormal.FeedQuestion

/-! costfirst.tex. Pushforward of the product of uniform seed measures. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Feed
open Connes.Dinur Connes.Dinur.Bridge BridgeJoin
open Signal (Draw)
open First First.Arc First.Stage First.Slot
open Wide (V Answer Lines through)
open Incidence (Pairing Design)
open Sampler (Plan)
open Finset
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
local notation "U" => Draw.uniform


variable {S X Y A B : Type} [Fintype S] [Nonempty S] [Fintype X] [Fintype Y]

/-- Factor a product of coordinate observables under the uniform function law (sec:intermediate). -/
lemma multipoint {J : Type} [Fintype J] [DecidableEq J] (f : J → S → ℝ) :
    (U (J → S)).E (fun u => ∏ j, f j (u j)) = ∏ j, (U S).E (f j) := by
  simp only [Draw.E,Draw.uniform,← mul_sum,← Fintype.prod_sum,Fintype.card_fun,
    Nat.cast_pow,← inv_pow,prod_mul_distrib,prod_const,card_univ]

/-- Indicator that both generated questions have prescribed values (sec:intermediate). -/
def hit (x x' : X) (y y' : Y) : ℝ := if x = x' then (if y = y' then 1 else 0) else 0

omit [Fintype X] [Fintype Y] in
/-- Coordinatewise hits multiply to the single event of matching both vectors (sec:intermediate). -/
lemma all_hit {J : Type} [Fintype J] (x u : J → X) (y v : J → Y) :
    (∏ j, hit (x j) (u j) (y j) (v j)) = hit x u y v := by
  by_cases e : x = u
  · subst u
    by_cases h : y = v
    · subst v
      simp [hit]
    rw [hit,if_pos rfl,if_neg h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (by simp [hit,hi])
  rw [hit,if_neg e]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp e
  exact prod_eq_zero (mem_univ i) (by simp [hit,hi])

#print axioms multipoint
#print axioms all_hit
end MIPStar.GapFormal.ScalePrice.Feed
