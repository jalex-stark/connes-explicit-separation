module

public import Connes.Amplify.Tensor
public import Mathlib
public import LeanMipstar.Game.Defs
public import LeanMipstar.Game.Basic

@[expose] public section
/-! Commuting correlations are closed under tensor powers, with no
finite-dimensional assumption on the realizing strategy. -/
namespace MIPStar.Connes.Amplify

open Spatial SchmidtSlice
open scoped InnerProductSpace ComplexOrder
noncomputable section

variable {X Y A B : Type} [Fintype A] [Fintype B] {n : ℕ}
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

def insert (S : CoStrategy X Y A B H)
    (T : CoStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) K) :
    CoStrategy (Fin (n+1) → X) (Fin (n+1) → Y) (Fin (n+1) → A) (Fin (n+1) → B)
      (Space H K) where
  ψ := pureVec S.ψ T.ψ
  norm_ψ := by rw [norm_pure,S.norm_ψ,T.norm_ψ,one_mul]
  alice x a := tensorOp (S.alice (x 0) (a 0)) (T.alice (fun i => x i.succ) (fun i => a i.succ))
  bob y b := tensorOp (S.bob (y 0) (b 0)) (T.bob (fun i => y i.succ) (fun i => b i.succ))
  alice_pos _ _ := tensor_pos (S.alice_pos _ _) (T.alice_pos _ _)
  bob_pos _ _ := tensor_pos (S.bob_pos _ _) (T.bob_pos _ _)
  alice_sum _ := tensor_tuple_sum _ _ (S.alice_sum _) (T.alice_sum _)
  bob_sum _ := tensor_tuple_sum _ _ (S.bob_sum _) (T.bob_sum _)
  comm _ _ _ _ := tensor_comm (S.comm _ _ _ _) (T.comm _ _ _ _)

theorem real_expect (S : CoStrategy X Y A B H) (x : X) (y : Y) (a : A) (b : B) :
    ⟪S.ψ,S.alice x a (S.bob y b S.ψ)⟫_ℂ = (S.corr x y a b : ℂ) := by
  have u := ContinuousLinearMap.nonneg_iff_isPositive.mpr (S.alice_pos x a)
  have v := ContinuousLinearMap.nonneg_iff_isPositive.mpr (S.bob_pos y b)
  have h := ContinuousLinearMap.nonneg_iff_isPositive.mp
    (Commute.mul_nonneg u v (S.comm x y a b))
  have w := (Complex.nonneg_iff.mp (h.inner_nonneg_right S.ψ)).2
  exact Complex.ext rfl w.symm

def emptyStrategy (S : CoStrategy X Y A B H) :
    CoStrategy (Fin 0 → X) (Fin 0 → Y) (Fin 0 → A) (Fin 0 → B) H where
  ψ := S.ψ
  norm_ψ := S.norm_ψ
  alice _ _ := 1
  bob _ _ := 1
  alice_pos _ _ := ContinuousLinearMap.nonneg_iff_isPositive.mp zero_le_one
  bob_pos _ _ := ContinuousLinearMap.nonneg_iff_isPositive.mp zero_le_one
  alice_sum _ := by simp
  bob_sum _ := by simp
  comm _ _ _ _ := rfl

end
end MIPStar.Connes.Amplify
