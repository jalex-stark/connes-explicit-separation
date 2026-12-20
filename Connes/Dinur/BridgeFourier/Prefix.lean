import Connes.Dinur.BridgeFourier.Mixed
import Connes.Dinur.BridgeFourier.Condition
import Connes.Dinur.BridgeFiber.Plan

/-! The unrestricted, prefix-conditioned seed law over the leading matrix.
This file is the first one to use the concrete sampling plans. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgeFourier
open MIPStar.Connes.Dinur.BridgeFiber
open Finset

lemma mean_fair {I : Type} [Fintype I] (f : I → ℝ) :
    mean f = ∑ i, fair I i * f i := by rw [mean, mul_sum]; rfl

lemma mean_fair_pair {I J : Type} [Fintype I] [Fintype J] (f : I × J → ℝ) :
    mean f = ∑ i, fair I i * ∑ j, fair J j * f (i,j) := by
  rw [mean_prod]
  simp_rw [mean_fair]

variable {F X K V Y W : Type} {Z : X → Type}
  [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y]
  [AddCommGroup W] [Module K W] [∀ x, AddCommGroup (Z x)] [∀ x, Module K (Z x)]
  [Fintype V] [Fintype W] [DecidableEq Y] [∀ x, Fintype (Z x)] [∀ x, DecidableEq (Z x)]
  [Fintype (V →ₗ[K] W)] (P : Plan F X K V Y W Z)

/-- Averaging over the prefix-conditioned shifts leaves every matrix equiprobable. -/
theorem raw_matrix (x : X) (i : V) (A : V →ₗ[K] W) :
    (∑ v, P.raw x i (A,v)) = fair (V →ₗ[K] W) A := by
  have hp (v : W) : fair (Seed K V W) (A,v) = fair (V →ₗ[K] W) A * fair W v := by
    simp [fair, Seed, Fintype.card_prod, mul_comm]
  simp only [Plan.raw, Plan.factor, hp, mul_assoc]
  rw [← mul_sum]
  have hs := prefix_shift_total (P.C x) (P.onto x) (P.b x) A i
  simp only [mul_assoc] at hs
  rw [hs, mul_one]

theorem raw_hit (x : X) (i : V) (s : Seed K V W) (hs : P.raw x i s ≠ 0) :
    P.C x (s.1 i + s.2) = P.b x := by
  by_contra h
  exact hs (by rw [Plan.raw, Plan.factor, if_neg h, mul_zero, mul_zero])

/-- The split includes all trailing rows and allowed shifts at the fixed actual index. -/
def rawSplit [CharP K 2] (x : X) [Fintype (V →ₗ[K] Z x)] (i : V) :
    Split (Seed K V W) (V →ₗ[K] Z x) where
  law := P.raw x i
  lead s := (P.C x).comp s.1
  nonneg := P.raw_nonneg x i
  push f := by
    letI := dualEnum K (V →ₗ[K] W)
    letI := dualEnum K (V →ₗ[K] Z x)
    let C : Onto K W (Z x) := ⟨P.C x, P.onto x⟩
    refine Eq.trans ?_ ((linearProbe (post V C) (post_onto V C)).mean_pull f)
    rw [Fintype.sum_prod_type, mean_fair]
    refine sum_congr rfl fun A _ => ?_
    change (∑ v, P.raw x i (A,v) * f ((P.C x).comp A)) = fair _ A * f ((P.C x).comp A)
    rw [← sum_mul, raw_matrix]

#print axioms raw_matrix
#print axioms rawSplit
end MIPStar.Connes.Dinur.BridgeFourier
