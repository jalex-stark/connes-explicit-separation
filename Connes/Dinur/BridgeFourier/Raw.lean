import Connes.Dinur.BridgeFourier.Prefix
import Connes.Dinur.BridgeFourier.Existence

/-!
# Fixed-play subspace inspection on actual matrix-and-shift seeds

The two sampling plans may have unrelated fields, index spaces and prefix depths.
The only hypothesis about the measured play is vanishing at every selected
position when inspection passes. All rank restrictions on fresh seeds come later.
-/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgeFourier
open MIPStar.Connes.Dinur.BridgeFiber
open Finset

variable {F X K V Y W : Type} {Z : X → Type}
  [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y]
  [AddCommGroup W] [Module K W] [∀ x, AddCommGroup (Z x)] [∀ x, Module K (Z x)]
  [Fintype V] [Fintype W] [DecidableEq Y] [∀ x, Fintype (Z x)] [∀ x, DecidableEq (Z x)]
  [CharP K 2] [Fintype K] [Fintype Y] [Fintype (V →ₗ[K] W)] [Fintype (V →ₗ[K] Y)]
  {F' X' K' V' Y' W' : Type} {Z' : X' → Type}
  [Field K'] [AddCommGroup V'] [Module K' V'] [AddCommGroup Y'] [Module K' Y']
  [AddCommGroup W'] [Module K' W'] [∀ x, AddCommGroup (Z' x)] [∀ x, Module K' (Z' x)]
  [Fintype V'] [Fintype W'] [DecidableEq Y'] [∀ x, Fintype (Z' x)] [∀ x, DecidableEq (Z' x)]
  [CharP K' 2] [Fintype K'] [Fintype Y'] [Fintype (V' →ₗ[K'] W')] [Fintype (V' →ₗ[K'] Y')]
  (P : Plan F X K V Y W Z) (Q : Plan F' X' K' V' Y' W' Z')
  (x : X) (y : X') (i : V) (k : V')
  (left : Fintype.card (Z x) ≤ Fintype.card Y)
  (right : Fintype.card (Z' y) ≤ Fintype.card Y')
  (z : Seed K V W → Seed K' V' W' → ℝ)
  (hz : ∀ s t, z s t ∈ Set.Icc (0 : ℝ) 1)

include left right hz

set_option maxHeartbeats 1200000 in
/-- For a fixed play, bound the missed joint mass under independent unrestricted
matrices and shifts conditioned to the indicated prefixes. -/
theorem raw_missed (pass : ((V →ₗ[K] Y) × (V' →ₗ[K'] Y')) → Prop)
    (vanish : ∀ H G, pass (H,G) → ∀ s t,
      P.C x (s.1 i + s.2) = P.b x → Q.C y (t.1 k + t.2) = Q.b y →
      ∀ (T : Y →ₗ[K] Z x) (U : Y' →ₗ[K'] Z' y),
        Function.Surjective T → Function.Surjective U →
        (P.C x).comp s.1 = T.comp H → (Q.C y).comp t.1 = U.comp G → z s t = 0) :
    mean (fun hg => bit (pass hg)) * (∑ s, P.raw x i s * ∑ t, Q.raw y k t * z s t) ≤
      max (rate Y (Z x)) (rate Y' (Z' y)) * (1 - mean (fun hg => bit (pass hg))) := by
  classical
  letI := mapFintype K V (Z x)
  letI := mapFintype K' V' (Z' y)
  letI := mapFintype K Y (Z x)
  letI := mapFintype K' Y' (Z' y)
  letI : Fintype (Onto K Y (Z x)) := Fintype.ofFinite _
  letI : Fintype (Onto K' Y' (Z' y)) := Fintype.ofFinite _
  letI : Nonempty (Onto K Y (Z x)) := Onto.nonempty_card left
  letI : Nonempty (Onto K' Y' (Z' y)) := Onto.nonempty_card right
  let a := rawSplit P x i
  let b := rawSplit Q y k
  have h : ∀ hg, pass hg → ∀ T : Onto K Y (Z x), ∀ U : Onto K' Y' (Z' y),
      a.payoff b z (T.val.comp hg.1, U.val.comp hg.2) = 0 := by
    rintro ⟨H,G⟩ hp T U
    apply Split.payoff_zero
    intro s t hs ht hsh hth
    exact vanish H G hp s t (raw_hit P x i s hs) (raw_hit Q y k t ht)
      T.val U.val T.property U.property hsh hth
  have hm := mixed_missed (a.payoff b z) pass (a.payoff_bounds b z hz) h
  rw [Split.payoff_mean] at hm
  exact hm

/-- Curried version for the nested uniform exposure law. -/
theorem raw_missed_fair (pass : (V →ₗ[K] Y) → (V' →ₗ[K'] Y') → Prop)
    [∀ H, DecidablePred (pass H)]
    (vanish : ∀ H G, pass H G → ∀ s t,
      P.C x (s.1 i + s.2) = P.b x → Q.C y (t.1 k + t.2) = Q.b y →
      ∀ (T : Y →ₗ[K] Z x) (U : Y' →ₗ[K'] Z' y),
        Function.Surjective T → Function.Surjective U →
        (P.C x).comp s.1 = T.comp H → (Q.C y).comp t.1 = U.comp G → z s t = 0) :
    (∑ H, fair _ H * ∑ G, fair _ G * (if pass H G then (1 : ℝ) else 0)) *
      (∑ s, P.raw x i s * ∑ t, Q.raw y k t * z s t) ≤
    max (rate Y (Z x)) (rate Y' (Z' y)) *
      (1 - ∑ H, fair _ H * ∑ G, fair _ G * (if pass H G then (1 : ℝ) else 0)) := by
  have h := raw_missed P Q x y i k left right z hz (fun hg => pass hg.1 hg.2) vanish
  have he (H G) : bit (pass H G) = if pass H G then (1 : ℝ) else 0 := by
    split
    · exact bit_true ‹_›
    · exact bit_false ‹_›
  rw [mean_fair_pair] at h
  simpa only [he] using h

#print axioms raw_missed
#print axioms raw_missed_fair
end MIPStar.Connes.Dinur.BridgeFourier
