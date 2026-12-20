import Connes.GapFormal.Mirrors
import Connes.Dinur.Mirrors

/-! Dinur/paper/ticketpremise.tex and paper/inspection.tex. Exact preservation
of synchronous commuting perfection at all seed pairs, for arbitrary decoders. -/
noncomputable section
namespace MIPStar.GapFormal
open Connes.Dinur Connes.Dinur.BridgeJoin Finset
open scoped InnerProductSpace Classical
set_option maxHeartbeats 1200000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Z D : Type} [Fintype D]

/-- Exact copies of projective effects imply synchronous correlations (sec:input). -/
theorem agree_of_projective [Fintype Z] (S : CoStrategy Z Z D D H)
    (proj : ∀ z a, IsStarProjection (S.alice z a))
    (eq : ∀ z a, S.alice z a S.ψ = S.bob z a S.ψ) :
    ∀ z a b, S.corr z z a b ≠ 0 → a = b := by
  intro z a b hab
  have same : ∑ c, S.corr z z a c = S.corr z z a a := by
    simp only [CoStrategy.corr, ← Complex.re_sum, ← inner_sum, ← map_sum,
      ← ContinuousLinearMap.sum_apply, ← eq, S.alice_sum, ContinuousLinearMap.one_apply]
    rw [← ContinuousLinearMap.mul_apply, (proj z a).isIdempotentElem.eq]
  by_contra hn
  rw [← sum_erase_add _ _ (mem_univ a), add_eq_right] at same
  exact hab ((sum_eq_zero_iff_of_nonneg
    (fun i _ => S.corr_isProb.nonneg z z a i)).mp same b
      (mem_erase.mpr ⟨Ne.symm hn, mem_univ _⟩))

/-- Ticket supplies the entire common list needed by the closed trials (sec:input). -/
theorem ticket_mirrors : Mirrors Ticket.spec.game.toGame.V := by
  obtain ⟨K,_,_,_,T,proj,h⟩ := Ticket.mirrored
  let S : Synchronous Ticket.Z (Fin 4) := ⟨T.corr, ⟨K,_,_,_,T,rfl⟩,
    agree_of_projective T (fun z a => (proj z a).1) (fun z a => (proj z a).2.2)⟩
  refine ⟨_,_,_,S,fun x => .inl (Ticket.spec.x.symm x),fun y => .inr (Ticket.spec.y.symm y),
    fun _ => id,fun _ => id,?_⟩
  intro x y a b hn
  apply Bool.eq_true_of_not_eq_false
  intro hf
  apply hn
  apply h
  simpa only [Equiv.apply_symm_apply] using hf

variable {I J L R X Y A B C : Type} [Fintype L] [Fintype R] [DecidableEq C]
    (T : Trial X Y A B C)

/-- The single-position test, including any additional deterministic checks (sec:input). -/
def cell (x : X) (y : Y) (a : A) (b : B) :=
  decide (T.left x y a = T.right x y b ∧ T.extra x y a b = true)

/-- Perfect play on the seed product. The tuples may repeat the original questions and have
arbitrary correlations across positions (sec:input). -/
theorem inspection_mirrors (h : Mirrors (cell T)) (dl : I → L → X) (dr : J → R → Y) :
    Mirrors (T.win dl dr) := by
  obtain ⟨Z',D',_,S,l,r,f,g,pass⟩ := h
  let e := Fintype.equivFin (L × R)
  refine ⟨_,_,_,S.pow (Fintype.card (L × R)),fun i k => l (dl i (e.symm k).1),
    fun j k => r (dr j (e.symm k).2),fun i a v w => f (dl i v) (a (e (v,w))),
    fun j b w v => g (dr j w) (b (e (v,w))),?_⟩
  intro i j a b hs
  simp only [Trial.win, decide_eq_true_eq]
  intro v w
  have hk := S.proj hs (e (v,w))
  simp only [Equiv.symm_apply_apply] at hk
  simpa only [cell, decide_eq_true_eq] using pass _ _ _ _ hk

/-- Comparison closure when all additional tests are vacuous (sec:input). -/
theorem inspection_comparison [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] [Fintype C]
    (hex : ∀ x y a b, T.extra x y a b = true) (dl : I → L → X) (dr : J → R → Y) :
    Comparison (freeGame (T.win dl dr)) := by
  refine ⟨L → R → C, inferInstance, fun i j a v w => T.left (dl i v) (dr j w) (a v w),
    fun i j b v w => T.right (dl i v) (dr j w) (b w v),?_⟩
  intro i j a b
  simp only [freeGame, Trial.win, decide_eq_true_eq, hex, and_true, funext_iff]

#print axioms agree_of_projective
#print axioms ticket_mirrors
#print axioms inspection_mirrors
#print axioms inspection_comparison
end MIPStar.GapFormal
