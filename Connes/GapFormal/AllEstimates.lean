import Connes.GapFormal.MatchingCost

/-! Dinur/paper/costexpose.tex and costproduct.tex. Arbitrary finite
strategies for the actual comparison product, including joint answers. -/
noncomputable section
namespace MIPStar.GapFormal.Signal
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.Transfer Connes.Dinur.CountLaw Finset
open scoped MatrixOrder
set_option maxHeartbeats 1200000

variable {n : ℕ} {X Y A B ι κ I : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Nonempty X] [Nonempty Y]
  {G : Game X Y A B} {r : Rates} {a : Price} {w : X → Y → ℝ}

/-- A single randomly chosen test can pay the actual subset cost, even if the strategy for the
product has no independent measurements (sec:expose). -/
theorem LocalCost.on_set (hw : LocalCost G r a w) (ht : G.total ≠ 0)
    (cmp : Comparison G) (S : Play n X Y A B ι κ) (T : Finset (Fin n))
    (hp : 0 < survive G S T) : OnSet G S r a w T := by
  classical
  obtain ⟨C, _, s, t, hst⟩ := cmp
  let l := Tᶜ.toList
  have hi (i) (h : i ∈ l) : i ∉ T := by simpa [l] using h
  have hψ : BridgeJoin.sq S.ψ = 1 := by rw [BridgeJoin.sq, S.norm_ψ, Complex.one_re]
  have htag := tag_match G T s t hst
  have h := hw.matching ht S.ψ (coarse (alice S) (tag T s)) (coarse (bob S) (tag T t))
    hψ l (nodup_toList _)
    (part (alice S) (tag T s)) (part (bob S) (tag T t))
    (by
      intro i h k z x y y'
      rw [coarse, coarse, alice_at S i z x y y', tag_update T s (hi i h), tag_update T s (hi i h)])
    (by
      intro i h k z x x' y
      rw [coarse, coarse, bob_at S i z x x' y, tag_update T t (hi i h), tag_update T t (hi i h)])
    (coarse_pos _ _) (coarse_pos _ _) (coarse_total _ _) (coarse_total _ _)
    (by
      intro i h k j a z x y y'
      simp only [part, alice_at S i z x y y', tag_update T s (hi i h)])
    (by
      intro i h k j b z x x' y
      simp only [part, bob_at S i z x x' y, tag_update T t (hi i h)])
    (part_pos _ _) (part_pos _ _) (part_total _ _) (part_total _ _)
    hp (joint_survive G S T _ _ htag)
  simpa only [OnSet, l, toList_toFinset, miss_survive G S T _ _ htag,
    shifted_survive G S w T _ _ htag] using h

/-- The covariance and entropy charges now come from the game and the strategy. All price rows
apply to this same play (sec:expose). -/
theorem all_estimates {p : I → Price} {c : I → Cut}
    (ht : G.total ≠ 0) (cmp : Comparison G) (hw : avg G w = 1)
    (hv : avg G (fun x y => (1-w x y)^2) ≤ r.var)
    (hj : ∀ i, (c i).j < n) (h : ∀ i, LocalCost G r (p i) w) :
    Estimates G n r p c := by
  refine stack_estimates (w:=w) (r:=r) (p:=p) (c:=c) G ht hw hv hj ?_
  intro ι κ _ _ _ _ S i T _ hp
  exact (h i).on_set ht cmp S T hp

#print axioms LocalCost.on_set
#print axioms all_estimates
end MIPStar.GapFormal.Signal
