import Connes.GapFormal.Mirrors

/-! Dinur/paper/hybrid.tex. Combining a string measurement with a controlled
second query on an independent shared state, retaining opposite copies. -/
noncomputable section
namespace MIPStar.GapFormal
open Spatial SchmidtSlice Connes.Amplify
open scoped InnerProductSpace ComplexOrder
set_option maxHeartbeats 1000000

variable {X Y A B Z : Type} [Fintype A] [Fintype B]
    {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

omit [CompleteSpace H] [CompleteSpace K] in
/-- A controlled tensor measurement sums to the identity (sec:usesquare). -/
private lemma adaptive_sum (M : A → H →L[ℂ] H) (N : A → B → K →L[ℂ] K)
    (hm : ∑ a, M a = 1) (hn : ∀ a, ∑ b, N a b = 1) :
    ∑ ab : A × B, tensorOp (M ab.1) (N ab.1 ab.2) = 1 := by
  rw [Fintype.sum_prod_type]
  ext z
  induction z using pure_induction with
  | hc => exact isClosed_eq (by fun_prop) (by fun_prop)
  | h0 => simp
  | ha u v hu hv => rw [map_add, map_add, hu, hv]
  | ht x y =>
    have hx : ∑ a, M a x = x := by rw [← ContinuousLinearMap.sum_apply,hm]; rfl
    have hy (a) : ∑ b, N a b y = y := by rw [← ContinuousLinearMap.sum_apply,hn]; rfl
    simp only [ContinuousLinearMap.sum_apply, pure_apply, ContinuousLinearMap.one_apply]
    have he (a : A) : ∑ b, pureVec (M a x) (N a b y) = pureVec (M a x) y :=
      (map_sum (insertR (M a x)) (fun b => N a b y) Finset.univ).symm.trans
        (congrArg (insertR (M a x)) (hy a))
    simp_rw [he]
    exact (map_sum (insertL y) (fun a => M a x) Finset.univ).symm.trans
      (congrArg (insertL y) hx)

/-- Choose each second question using the corresponding first outcome (sec:usesquare). -/
private def adapt (S : CoStrategy X X A A H) (T : CoStrategy Y Y B B K)
    (f : Z → X) (g : Z → A → Y) : CoStrategy Z Z (A × B) (A × B) (Space H K) where
  ψ := pureVec S.ψ T.ψ
  norm_ψ := by rw [norm_pure, S.norm_ψ, T.norm_ψ, one_mul]
  alice z a := tensorOp (S.alice (f z) a.1) (T.alice (g z a.1) a.2)
  bob z b := tensorOp (S.bob (f z) b.1) (T.bob (g z b.1) b.2)
  alice_pos _ _ := tensor_pos (S.alice_pos _ _) (T.alice_pos _ _)
  bob_pos _ _ := tensor_pos (S.bob_pos _ _) (T.bob_pos _ _)
  alice_sum z := adaptive_sum (S.alice (f z)) (fun a => T.alice (g z a))
    (S.alice_sum (f z)) (fun a => T.alice_sum (g z a))
  bob_sum z := adaptive_sum (S.bob (f z)) (fun a => T.bob (g z a))
    (S.bob_sum (f z)) (fun a => T.bob_sum (g z a))
  comm _ _ _ _ := tensor_comm (S.comm _ _ _ _) (T.comm _ _ _ _)

/-- A synchronous list can be used as the control for a second synchronous list. Both lists can
act on arbitrary Hilbert spaces (sec:usesquare). -/
def Synchronous.control (S : Synchronous X A) (T : Synchronous Y B)
    (f : Z → X) (g : Z → A → Y) : Synchronous Z (A × B) where
  corr x y a b := S.corr (f x) (f y) a.1 b.1 * T.corr (g x a.1) (g y b.1) a.2 b.2
  qc_mem := by
    obtain ⟨H',_,_,_,U,hu⟩ := S.qc_mem
    obtain ⟨K',_,_,_,V,hv⟩ := T.qc_mem
    refine ⟨Space H' K',inferInstance,inferInstance,inferInstance,adapt U V f g,?_⟩
    funext x y a b
    simp only [CoStrategy.corr,adapt,pure_apply,pure_inner]
    rw [real_expect U, real_expect V, hu, hv, ← Complex.ofReal_mul, Complex.ofReal_re]
  agree z a b h := by
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h
    have he := S.agree _ _ _ h₁
    rw [he] at h₂
    exact Prod.ext he (T.agree _ _ _ h₂)

#print axioms Synchronous.control
end MIPStar.GapFormal
