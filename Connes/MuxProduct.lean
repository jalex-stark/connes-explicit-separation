module

public import Connes.Amplify.Product

@[expose] public section
/-! MUX §9. In the second tensor factor each player can choose a
measurement as a function of that player's first answer. This extends
Amplify.Tensor and Amplify.Product to local conditioning. -/
namespace MIPStar.Connes.Mux

open Spatial SchmidtSlice ContinuousLinearMap Amplify
open scoped InnerProductSpace TensorProduct ComplexOrder
noncomputable section

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]

theorem adapted_sum {I J : Type} [Fintype I] [Fintype J]
    (p : I → H →L[ℂ] H) (q : I → J → K →L[ℂ] K)
    (hp : ∑ i, p i = 1) (hq : ∀ i, ∑ j, q i j = 1) :
    (∑ u : I × J, tensorOp (p u.1) (q u.1 u.2)) = 1 := by
  rw [Fintype.sum_prod_type]
  ext z
  induction z using pure_induction with
  | hc => exact isClosed_eq (by fun_prop) (by fun_prop)
  | h0 => simp
  | ha u v hu hv => rw [map_add,map_add,hu,hv]
  | ht x y =>
    have hx : ∑ i, p i x = x := by rw [← _root_.sum_apply,hp]; rfl
    have hy (i) : ∑ j, q i j y = y := by rw [← _root_.sum_apply,hq]; rfl
    simp only [_root_.sum_apply,pure_apply,one_apply_eq_self]
    have v (i : I) : ∑ j, pureVec (p i x) (q i j y) = pureVec (p i x) y :=
      (map_sum (insertR (p i x)) (fun j => q i j y) Finset.univ).symm.trans
        (congrArg (insertR (p i x)) (hy i))
    simp_rw [v]
    exact (map_sum (insertL y) (fun i => p i x) Finset.univ).symm.trans
      (congrArg (insertL y) hx)

variable [CompleteSpace H] [CompleteSpace K]
    {X Y A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (S : CoStrategy X Y A B H) (T : CoStrategy (X × A) (Y × B) C D K)

def adapt : CoStrategy X Y (A × C) (B × D) (Space H K) where
  ψ := pureVec S.ψ T.ψ
  norm_ψ := by rw [norm_pure,S.norm_ψ,T.norm_ψ,one_mul]
  alice x u := tensorOp (S.alice x u.1) (T.alice (x,u.1) u.2)
  bob y v := tensorOp (S.bob y v.1) (T.bob (y,v.1) v.2)
  alice_pos _ _ := tensor_pos (S.alice_pos _ _) (T.alice_pos _ _)
  bob_pos _ _ := tensor_pos (S.bob_pos _ _) (T.bob_pos _ _)
  alice_sum x := adapted_sum (S.alice x) (fun i => T.alice (x,i))
    (S.alice_sum x) (fun _ => T.alice_sum _)
  bob_sum y := adapted_sum (S.bob y) (fun i => T.bob (y,i))
    (S.bob_sum y) (fun _ => T.bob_sum _)
  comm _ _ _ _ := tensor_comm (S.comm _ _ _ _) (T.comm _ _ _ _)

theorem adapt_corr (x : X) (y : Y) (u : A × C) (v : B × D) :
    (adapt S T).corr x y u v = S.corr x y u.1 v.1 * T.corr (x,u.1) (y,v.1) u.2 v.2 := by
  simp only [CoStrategy.corr,adapt,pure_apply,pure_inner]
  rw [real_expect S,real_expect T,← Complex.ofReal_mul,Complex.ofReal_re]
  rfl

#print axioms adapt_corr
end
end MIPStar.Connes.Mux
