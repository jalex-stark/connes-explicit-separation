import scratch.connes.Thom.Main
import scratch.connes.Thom.Refine
import scratch.connes.Thom.Principal

/-! Arbitrary filters, including principal filters and non-ultrafilters.
The same compression and universal-gap hypotheses suffice. -/
namespace MIPStar.Connes.Thom

open ConnesMetric Filter
noncomputable section

variable {d : ℕ → ℕ} {h k : ℕ} (F : Filter ℕ) [∀ n, NeZero (d n)]

/-- A universal-gap compressor normalizes in the matrix product along any filter. -/
theorem normalization_filter (H : Fin h → U F d) (T : Fin k → U F d)
    (inc : ∀ i, H i ∈ Subgroup.closure (Set.range T))
    (comp : ∀ i j, T j * H i * (T j)⁻¹ ∈ Subgroup.closure (Set.range H))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hg : Compress.Gap H a)
    (ht : Compress.Gap T b) : Normalized H T := by
  apply Normalized.of_refinements
  intro ω ho
  let p := pushU d ho
  have hi (i) : p (H i) ∈ Subgroup.closure (Set.range (fun j => p (T j))) :=
    push_word p (inc i)
  have hc (i j) : p (T j) * p (H i) * (p (T j))⁻¹ ∈
      Subgroup.closure (Set.range (fun i => p (H i))) := by
    simpa only [map_mul,map_inv] using push_word p (comp i j)
  rcases ω.le_cofinite_or_eq_pure with hf | ⟨n,rfl⟩
  · rw [Nat.cofinite_eq_atTop] at hf
    exact normalization ω hf _ _ hi hc ha hb (push_gap p hg) (push_gap p ht)
  · exact internal_normalization (internal_pure n _) (internal_pure n _) hi hc

/-- The marked commutator vanishes for a certificate over any filter. -/
theorem marked_filter {H : Fin h → U F d} {T : Fin k → U F d} {t a y : U F d} {κ μ : ℝ}
    (c : Compress.Certificate H T t a y κ μ) :
    a * (t*y*t⁻¹) * a⁻¹ * (t*y*t⁻¹)⁻¹ = 1 :=
  (normalization_filter F H T c.inClosure c.compress c.root_pos c.all_pos c.roots c.full).marked
    (Subgroup.subset_closure c.t_mem) (Subgroup.subset_closure c.d_mem) c.central

/-- Matrix normalization for products along arbitrary filters. -/
theorem matrix_normalization_filter : ConnesMetric.MatrixNormalization F := by
  intro d hd x s b hp hb
  letI : ∀ n, NeZero (d n) := hd
  obtain ⟨H,T,c⟩ := Compress.rel_certificate hp hb
  exact marked_filter F c

/-- The 32-slot rigidity premise for products along arbitrary filters. -/
theorem rigidity_filter : ConnesThirty.Rigidity F := by
  intro d hd a b c r t y hp
  letI : ∀ n, NeZero (d n) := hd
  obtain ⟨H,T,hc⟩ := Compress.seven_certificate hp
  rw [ConnesSeven.formula]
  exact marked_filter F hc

#print axioms normalization_filter
#print axioms marked_filter
#print axioms matrix_normalization_filter
#print axioms rigidity_filter

end
end MIPStar.Connes.Thom
