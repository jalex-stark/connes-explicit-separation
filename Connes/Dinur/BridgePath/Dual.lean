import Connes.Dinur.BridgePath.Walsh
import Connes.Dinur.BridgePath.Sampler

/-! Character completeness for the binary pairing. A regularization step
can extend zero or repeated source columns without losing any detection. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgePath
open Finset

variable {U J : Type} [Fintype U] [AddCommGroup U]

/-- Every additive Boolean character occurs as a row of the nondegenerate
symmetric pairing. This limits the eventual union to |U|−1 nonzero rows. -/
theorem Twist.complete (H : Twist U) (hsym : ∀ u w, H.bit u w = H.bit w u)
    (hinj : Function.Injective H.bit) {f : U → Bool} (hf : Parity f) :
    ∃ u, H.bit u = f := by
  classical
  by_contra h
  have row (u : U) :
      (∑ v, unif v * (sgn (H.bit u v) * sgn (f v))) = 0 := by
    have diff : ∃ v, (H.bit u v ^^ f v) = true := by
      by_contra hn
      apply h
      refine ⟨u,funext fun v => ?_⟩
      have hm : (H.bit u v ^^ f v) ≠ true := fun hv => hn ⟨v,hv⟩
      revert hm
      cases H.bit u v <;> cases f v <;> simp
    simpa only [sgn_xor] using parity_mean_zero ((H.right u).xor hf) diff
  have col (v : U) :
      (∑ u, unif u * sgn (H.bit u v)) = if v = 0 then 1 else 0 := by
    by_cases hv : v = 0
    · simp [hv, H.zero_right, sgn, unif_total]
    rw [if_neg hv]
    exact parity_mean_zero (H.left v)
      (by obtain ⟨u,hu⟩ := H.detects hinj hv; exact ⟨u, (hsym u v).trans hu⟩)
  have bad : (0 : ℝ) = unif (0 : U) := by
    calc
      _ = ∑ u, unif u * ∑ v, unif v * (sgn (H.bit u v) * sgn (f v)) := by simp [row]
      _ = ∑ v, (unif v * sgn (f v)) * ∑ u, unif u * sgn (H.bit u v) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun v _ => sum_congr rfl fun u _ => ?_
        ring
      _ = _ := by
        simp only [col, mul_ite, mul_one, mul_zero]
        simp [hf.zero, sgn]
  have hu : 0 < Fintype.card U := Fintype.card_pos
  exact (show 0 < unif (0 : U) by unfold unif; positivity).ne' bad.symm

private theorem filler (size : 3 ≤ Fintype.card U) (x : U) :
    ∃ y, y ≠ 0 ∧ x ≠ y := by
  classical
  have h : ({0,x} : Finset U).card < (univ : Finset U).card := by
    have hc := card_insert_le (0 : U) {x}
    rw [card_singleton] at hc
    rw [card_univ]
    omega
  obtain ⟨y,_,hy⟩ := exists_mem_notMem_of_card_lt_card h
  simp only [mem_insert, mem_singleton, not_or] at hy
  exact ⟨y,hy.1,Ne.symm hy.2⟩

private theorem extend_pair (size : 3 ≤ Fintype.card U) (x y : U) :
    ∃ a b : U, (a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b) ∧
      ∀ f : U → Bool, Parity f → (f x || f y) = true → (f a || f b) = true := by
  by_cases hx : x = 0
  · subst x
    by_cases hy : y = 0
    · subst y
      obtain ⟨a,ha,_⟩ := filler size 0
      obtain ⟨b,hb,hab⟩ := filler size a
      exact ⟨a,b,⟨ha,hb,hab⟩, fun f hf h => by simp [hf.zero] at h⟩
    obtain ⟨b,hb,hyb⟩ := filler size y
    refine ⟨y,b,⟨hy,hb,hyb⟩,fun f hf h => ?_⟩
    simp [hf.zero] at h
    simp [h]
  by_cases hy : y = 0
  · subst y
    obtain ⟨b,hb,hxb⟩ := filler size x
    refine ⟨x,b,⟨hx,hb,hxb⟩,fun f hf h => ?_⟩
    simp [hf.zero] at h
    simp [h]
  by_cases he : x = y
  · subst y
    obtain ⟨b,hb,hxb⟩ := filler size x
    refine ⟨x,b,⟨hx,hb,hxb⟩,fun f _ h => ?_⟩
    simp at h
    simp [h]
  exact ⟨x,y,⟨hx,hy,he⟩,fun _ _ h => h⟩

theorem Source.regularize [Fintype J] (D : Source J U) (size : 3 ≤ Fintype.card U)
    {d : ℕ} (good : D.Good d) : ∃ D' : Source J U, D'.Regular ∧ D'.Good d := by
  choose a b h using fun j => extend_pair size (D.left j) (D.right j)
  refine ⟨⟨a,b⟩, (fun j => (h j).1), ?_⟩
  intro f hf hn
  refine (good f hf hn).trans (Finset.card_le_card ?_)
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _, (h j).2 f hf (mem_filter.mp hj).2⟩

#print axioms Twist.complete
#print axioms Source.regularize
end MIPStar.Connes.Dinur.BridgePath
