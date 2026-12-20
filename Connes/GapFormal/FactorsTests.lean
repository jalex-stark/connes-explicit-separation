import Connes.GapFormal.FactorsLabels

/-! PRODUCT_CODE.md §2, correl.tex eq:correl. Every tested subset of a single play. -/
noncomputable section
namespace MIPStar.GapFormal.Independent
open Finset
open scoped Classical
set_option maxHeartbeats 1000000
variable {n : ℕ} {X Y A B : Fin n → Type}

open Connes.Dinur Connes.Dinur.Bridge Finset Function
open scoped MatrixOrder
set_option maxHeartbeats 1600000

variable {ι κ : Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (A i)]
  [∀ i, Fintype (B i)]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {G : ∀ i, Game (X i) (Y i) (A i) (B i)} {ρ δ a : ℝ} (S : Play X Y A B ι κ)

/-- The probability of passing any fixed set of coordinates is nonnegative (eq:correl). -/
lemma survive_nn (G : ∀ i, Game (X i) (Y i) (A i) (B i)) (T : Finset (Fin n)) : 0 ≤ survive G S T :=
  ((game G).winProb_nonneg S.corr_isProb).trans
    ((survive_all G S).symm.le.trans (survive_mono G S (subset_univ T)))

/-- A fixed set of comparisons, including the case of zero accepted mass. There are no
conditional assumptions on the repeated measurements or the answer distribution (eq:correl). -/
theorem tested [∀ i, Nonempty (A i)] [∀ i, Nonempty (B i)] (cmp : ∀ i, Comparison (G i))
    (ht : ∀ i, (G i).total ≠ 0) (hq : ∀ i, (G i).qValue ≤ 1 - δ) (hd : 0 ≤ δ)
    (mc : ∀ i, Correlation (G i) ρ) (hr : 0 ≤ ρ) (hu : ρ < 1) (ha : 0 < a) (hb : a ≤ 1)
    (T : Finset (Fin n)) :
    (1-ρ) * (a*(1-a)*δ * (Tᶜ.card:ℝ) * survive G S T -
      (1-a) * ∑ i ∈ Tᶜ, (survive G S T - survive G S (insert i T))) ≤
      a * (2 * survive G S T * (-Real.log (survive G S T))) := by
  classical
  haveI : ∀ i, Nonempty (X i) := by
    intro i
    by_contra! h
    exact ht i (by simp [Game.total])
  haveI : ∀ i, Nonempty (Y i) := by
    intro i
    by_contra! h
    exact ht i (by simp [Game.total])
  rcases (survive_nn S G T).eq_or_lt with hz | hp
  · have he (i : Fin n) : survive G S (insert i T) = 0 :=
      le_antisymm ((survive_mono G S (subset_insert _ _)).trans hz.ge) (survive_nn S G _)
    simp [he, ← hz]
  unfold Comparison at cmp
  choose C d s t hst using cmp
  let l := Tᶜ.toList
  have hi (i) (h : i ∈ l) : i ∉ T := by simpa [l] using h
  have hψ : BridgeJoin.sq S.ψ = 1 := by rw [BridgeJoin.sq, S.norm_ψ, Complex.one_re]
  have htag := tag_match G T s t hst
  have h := matching_exposure S.ψ (coarse (alice S) (tag T s)) (coarse (bob S) (tag T t))
    ht hq hd mc hr hu ha hb hψ l (nodup_toList _)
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
  simpa only [l, length_toList, toList_toFinset, miss_survive G S T _ _ htag] using h

#print axioms tested

end MIPStar.GapFormal.Independent
