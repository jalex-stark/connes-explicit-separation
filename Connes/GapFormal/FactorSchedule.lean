import Connes.GapFormal.FactorsSharp
import Connes.GapFormal.Scale

/-! PRODUCT_CODE.md §4 and correl.tex, eq:update. Apply a certified sharp schedule
to independent factors with different question and answer alphabets. -/
noncomputable section
namespace MIPStar.GapFormal.Independent
open Connes.Dinur Connes.Dinur.Block
set_option maxHeartbeats 1200000

/-- Every certificate for the scaled recurrence bounds joint strategies on the
entire product of possibly different games (eq:update). -/
theorem certified_product {n a b : ℕ} {X Y A B : Fin n → Type}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    [∀ i, Nonempty (A i)] [∀ i, Nonempty (B i)]
    (G : ∀ i, Game (X i) (Y i) (A i) (B i)) {ρ δ g : ℝ}
    (cmp : ∀ i, Comparison (G i)) (mc : ∀ i, Correlation (G i) ρ)
    (hr : 0 ≤ ρ) (hu : ρ < 1) (hd : 0 < δ)
    (hq : ∀ i, (G i).qValue ≤ 1 - δ) (hc : ∀ i, (G i).coValue = 1)
    (hb : 0 < b) (hg : 2/(1-ρ) ≤ (a:ℝ)/b) (hn : 0 < n)
    (cert : ∀ x d, Rate.Bounds a b n x d → Monotone x → x 0 = 0 → (M:ℝ) ≤ x 1 → g ≤ x n) :
    (game G).coValue = 1 ∧ (game G).qValue ≤ Real.exp (-(δ*g/1000000)) := by
  have ht := fun i => Connes.Amplify.nonzero_of_perfect (G i) (hc i)
  refine ⟨perfect G hc,Game.qValue_le _ (Real.exp_pos _).le ?_⟩
  intro ι κ _ _ _ _ S
  rw [← chances_all]
  by_cases hs : 0 < chances G S n
  · obtain ⟨x,d,h,m,e,l,v⟩ := scale_sequence (chances G S) (chances_zero S ht)
      (chances_mono S G) hs hd hu hb hg hn
      (fun _ hi => correlated_step S cmp ht hq hd.le mc hr hu hi)
    have k := (le_div_iff₀ hd).mp ((cert x d h m e l).trans_eq v)
    rw [← Real.log_le_iff_le_exp hs]
    norm_num only [M, Nat.cast_ofNat] at k
    linarith only [k]
  · exact (le_of_not_gt hs).trans (Real.exp_pos _).le

#print axioms certified_product
end MIPStar.GapFormal.Independent
