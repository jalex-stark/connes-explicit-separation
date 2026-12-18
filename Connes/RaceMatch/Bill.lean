module

public import Connes.CapPrice.Both
public import Connes.RaceMatch.Pooled
public import Connes.CapPrice.Bill
public import Connes.ShortBand.Weighted

@[expose] public section
/-!
# The bill for both orientations of the capped matching

At an edge of defect δ, both orientations have equal testing weight
min(δ,1/32) times the larger vertex mass. Together they pay for
both endpoint prices. Only the matching is chosen using raw defects.
-/
namespace MIPStar.Connes.RaceMatch

open Matrix ThomGame.Analysis Crown Terminal Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m h : ℕ} {W : Fin h → UnitaryMatrix m} {g : ℝ} {w : Window}
open OneMatch (price Edge total)
open QuickMatch (Control)
open CapPrice (Sample src dst cap unitCost sample cap_pos reverse_edge src_inj dst_inj)
open Bands (mass)
variable [NeZero m] [NeZero h]

theorem bill (hw : Works w g) (P : MatrixScalarGapPartition W g)
    (hne : ∀ i, P.E i ≠ 0) (ht : Control w W)
    {c : Fin P.n → Fin P.n → ℝ} {M : Finset (Fin P.n × Fin P.n)}
    (hm : IsFinitePairMatching (fun i j => 0 < c i j) M)
    (he : ∀ i j, 0 < c i j → Edge W w.steps (P.E i) (P.E j) (c i j)) :
    (∑ i, price (fun i j => cap (c i j)) M w.rho i * mass (P.E i)) ≤ unitCost w := by
  let A (e : M ⊕ M) := P.E (src M e)
  let B (e : M ⊕ M) := P.E (dst M e)
  let v (e : M) := c e.val.1 e.val.2
  let u := Sum.elim v v
  have ev (e : M) : Edge W w.steps (P.E e.val.1) (P.E e.val.2) (v e) :=
    he _ _ (hm.1 e.val e.property).1
  have hu (e : M ⊕ M) : Edge W w.steps (A e) (B e) (u e) := by
    cases e with
    | inl f => exact ev f
    | inr f => exact reverse_edge (P.projection _) (P.projection _) (ev f)
  have hv (e : M ⊕ M) : ∃ V, Sample W w.steps (u e) (A e) (B e) V :=
    sample P hne (short hw P hne) (hu e)
  choose V h using hv
  have hl : Pairwise (fun e f : M ⊕ M => A e * A f = 0) :=
    fun _ _ h => P.orthogonal (fun h' => h (src_inj hm h'))
  have hr : Pairwise (fun e f : M ⊕ M => B e * B f = 0) :=
    fun _ _ h => P.orthogonal (fun h' => h (dst_inj hm h'))
  have hs := pool hw ht A B V u (fun _ => P.projection _) (fun _ => P.projection _)
    hl hr (fun _ => P.reducing _) h
  have hh (e : M ⊕ M) : cap (u e) * mass (A e) ≤ u e * hsNorm (V e)^2 := by
    rw [(h e).mass]
    exact mul_le_mul_of_nonneg_left (le_max_left ..) (cap_pos (h e).positive).le
  have hk := (sum_le_sum (s:=univ) fun e _ => hh e).trans hs
  rw [Fintype.sum_sum_type,← Finset.sum_add_distrib] at hk
  have hz : ∑ i, mass (P.E i) = 1 := by
    unfold mass
    rw [← Complex.re_sum,← normalizedTrace_sum,P.sum_one,normalizedTrace_one,Complex.one_re]
  rw [total _ hz]
  simp only [mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hk (by norm_num : (0:ℝ) ≤ 128))

end
end MIPStar.Connes.RaceMatch
