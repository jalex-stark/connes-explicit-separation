import LeanMipstar.NPA.Archimedean

/-!
# Separation: a state that is nonpositive on a non-certified element

If `b - star b` lies in the ideal of the relations and `b ∉ cone`, there is an `ℝ`-linear
functional `L` on the algebra that is nonnegative on the cone, vanishes on skew-adjoint elements,
takes the value `1` at `1`, and satisfies `L b ≤ 0` (`NPA.exists_separating_state`).

The proof applies the M. Riesz extension theorem to the convex cone
`{m + k - t • b | m ∈ cone, k skew-adjoint, 0 ≤ t}` and the functional `c • 1 ↦ c` on `ℝ ∙ 1`.
The order-unit property of `1` (`NPA.exists_orderUnit`) is the density hypothesis.
-/

namespace MIPStar
namespace NPA

variable {X Y A B : Type} [Fintype A] [Fintype B]

theorem star_of_mem_sos {s : Alg X Y A B} (hs : s ∈ sos X Y A B) : star s = s := by
  induction hs using AddSubmonoid.closure_induction with
  | mem m hm =>
    obtain ⟨p, P, hP, rfl⟩ := sosGens_iff.mp hm
    have hPs : star P = P := by
      rcases hP with rfl | ⟨x, a, rfl⟩ | ⟨y, b, rfl⟩
      · exact star_one _
      · exact star_e x a
      · exact star_f y b
    rw [star_mul, star_mul, star_star, hPs, mul_assoc]
  | zero => exact star_zero _
  | add s t _ _ hs ht => rw [star_add, hs, ht]

theorem real_smul_eq (c : ℝ) (p : Alg X Y A B) : c • p = (c : ℂ) • p :=
  RCLike.real_smul_eq_coe_smul (K := ℂ) c p

/-- If `b = m + k` with `m ∈ cone`, `k` skew-adjoint, and `b - star b` lies in the ideal, then
`b ∈ cone`. -/
theorem mem_cone_of_add_skew {b m k : Alg X Y A B} (hm : m ∈ cone X Y A B) (hk : star k = -k)
    (hb : b - star b ∈ relIdeal X Y A B) (hbmk : b = m + k) : b ∈ cone X Y A B := by
  obtain ⟨s, hs, i, hi, rfl⟩ := hm
  have h2k : (2 : ℂ) • k ∈ relIdeal X Y A B := by
    have : (2 : ℂ) • k = (b - star b) - (i - star i) := by
      rw [hbmk, star_add, star_add, star_of_mem_sos hs, hk, two_smul]; abel
    rw [this]
    exact TwoSidedIdeal.sub_mem _ hb (TwoSidedIdeal.sub_mem _ hi (relIdeal_star hi))
  have hk' : k ∈ relIdeal X Y A B := by
    have := relIdeal_smul (1 / 2 : ℂ) h2k
    rwa [smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul] at this
  exact ⟨s, hs, i + k, TwoSidedIdeal.add_mem _ hi hk', by rw [hbmk, add_assoc]⟩

/-- Every element is a self-adjoint part plus a skew-adjoint part. -/
theorem sa_skew_decomp (y : Alg X Y A B) :
    star ((1 / 2 : ℂ) • (y + star y)) = (1 / 2 : ℂ) • (y + star y) ∧
    star ((1 / 2 : ℂ) • (y - star y)) = -((1 / 2 : ℂ) • (y - star y)) ∧
    y = (1 / 2 : ℂ) • (y + star y) + (1 / 2 : ℂ) • (y - star y) := by
  have h : star (1 / 2 : ℂ) = 1 / 2 := by
    rw [Complex.star_def, map_div₀, map_one, Complex.conj_ofNat]
  refine ⟨?_, ?_, ?_⟩
  · rw [star_smul, h, star_add, star_star, add_comm]
  · rw [star_smul, h, star_sub, star_star, ← smul_neg, neg_sub]
  · rw [← smul_add]; module

/-- The cone used for the separation. -/
def sepCone (b : Alg X Y A B) : Set (Alg X Y A B) :=
  {z | ∃ m ∈ cone X Y A B, ∃ k, star k = -k ∧ ∃ t : ℝ, 0 ≤ t ∧ z = m + k - (t : ℂ) • b}

theorem sepCone_add {b z w : Alg X Y A B} (hz : z ∈ sepCone b) (hw : w ∈ sepCone b) :
    z + w ∈ sepCone b := by
  obtain ⟨m, hm, k, hk, t, ht, rfl⟩ := hz
  obtain ⟨m', hm', k', hk', t', ht', rfl⟩ := hw
  refine ⟨m + m', cone_add hm hm', k + k', by rw [star_add, hk, hk', neg_add], t + t',
    add_nonneg ht ht', ?_⟩
  rw [Complex.ofReal_add, add_smul]; abel

theorem sepCone_smul {b z : Alg X Y A B} {c : ℝ} (hc : 0 < c) (hz : z ∈ sepCone b) :
    c • z ∈ sepCone b := by
  obtain ⟨m, hm, k, hk, t, ht, rfl⟩ := hz
  refine ⟨(c : ℂ) • m, cone_real_smul hc.le hm, (c : ℂ) • k, ?_, c * t,
    mul_nonneg hc.le ht, ?_⟩
  · rw [star_real_smul, hk, smul_neg]
  · rw [real_smul_eq, smul_sub, smul_add, Complex.ofReal_mul, mul_smul]

/-- The separation cone as a `ConvexCone`. -/
def sepConvexCone (b : Alg X Y A B) : ConvexCone ℝ (Alg X Y A B) where
  carrier := sepCone b
  smul_mem' _ hc _ hz := sepCone_smul hc hz
  add_mem' _ hz _ hw := sepCone_add hz hw

theorem cone_add_skew_of_cone_neg_one {b k : Alg X Y A B} {m : Alg X Y A B}
    (hm : m ∈ cone X Y A B) (hk : star k = -k) (h : -1 = m + k) (hsb : star b = b) :
    ∃ m' ∈ cone X Y A B, ∃ k', star k' = -k' ∧ b = m' + k' := by
  obtain ⟨N, hN, -⟩ := exists_orderUnit hsb
  -- increase `N` to be nonnegative
  set N' := max N 0
  have hN' : (N' : ℂ) • 1 + b ∈ cone X Y A B := by
    have : (N' : ℂ) • (1 : Alg X Y A B) + b = ((N : ℂ) • 1 + b) + ((N' - N : ℝ) : ℂ) • 1 := by
      rw [Complex.ofReal_sub, sub_smul]; abel
    rw [this]
    exact cone_add hN (real_smul_one_mem_cone (by simp [N']))
  refine ⟨((N' : ℂ) • 1 + b) + (N' : ℂ) • m, cone_add hN' (cone_real_smul (le_max_right _ _) hm),
    (N' : ℂ) • k, by rw [star_real_smul, hk, smul_neg], ?_⟩
  have : (N' : ℂ) • (-1 : Alg X Y A B) = (N' : ℂ) • m + (N' : ℂ) • k := by rw [h, smul_add]
  rw [smul_neg] at this
  calc b = ((N' : ℂ) • 1 + b) + -((N' : ℂ) • (1 : Alg X Y A B)) := by abel
    _ = _ := by rw [this]; abel

/-- **Separation.** If `b - star b` lies in the ideal of the relations and `b` is not in the cone,
some real state (nonnegative on the cone, zero on skew-adjoint elements, `1` at `1`) is
nonpositive at `b`. -/
theorem exists_separating_state {b : Alg X Y A B} (hb : b - star b ∈ relIdeal X Y A B)
    (hbn : b ∉ cone X Y A B) :
    ∃ L : Alg X Y A B →ₗ[ℝ] ℝ, (∀ m ∈ cone X Y A B, 0 ≤ L m) ∧
      (∀ k, star k = -k → L k = 0) ∧ L 1 = 1 ∧ L b ≤ 0 := by
  -- `b` is not of the form `m + k`
  have hb1 : ∀ m ∈ cone X Y A B, ∀ k, star k = -k → b ≠ m + k :=
    fun m hm k hk h => hbn (mem_cone_of_add_skew hm hk hb h)
  -- `-1` is not of the form `m + k`
  have hneg : ∀ m ∈ cone X Y A B, ∀ k, star k = -k → (-1 : Alg X Y A B) ≠ m + k := by
    intro m hm k hk h
    obtain ⟨hsa, hsk, hdec⟩ := sa_skew_decomp b
    obtain ⟨m', hm', k', hk', hb'⟩ := cone_add_skew_of_cone_neg_one hm hk h hsa
    refine hb1 m' hm' (k' + (1 / 2 : ℂ) • (b - star b)) ?_ ?_
    · rw [star_add, hk', hsk, neg_add]
    · rw [← add_assoc, ← hb', ← hdec]
  have h1 : (1 : Alg X Y A B) ≠ 0 := one_ne_zero
  let f₀ : Alg X Y A B →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton (1 : Alg X Y A B) (1 : ℝ) h1
  have hf₀ : ∀ z : f₀.domain, ∃ c : ℝ, (z : Alg X Y A B) = c • 1 ∧ f₀ z = c := by
    rintro ⟨z, hz⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    exact ⟨c, rfl, by
      simp [f₀, LinearPMap.mkSpanSingleton'_apply]⟩
  have hnn : ∀ x : f₀.domain, (x : Alg X Y A B) ∈ sepConvexCone b → 0 ≤ f₀ x := by
    rintro z ⟨m, hm, k, hk, t, ht, hz⟩
    obtain ⟨c, hc, hfc⟩ := hf₀ z
    rw [hfc]
    by_contra hneg'
    push_neg at hneg'
    -- `t • b = m + k - c • 1`
    have htb : (t : ℂ) • b = (m + ((-c : ℝ) : ℂ) • 1) + k := by
      rw [real_smul_eq] at hc
      rw [Complex.ofReal_neg, neg_smul, ← hc, hz]; abel
    have hmc : m + ((-c : ℝ) : ℂ) • 1 ∈ cone X Y A B :=
      cone_add hm (real_smul_one_mem_cone (by linarith))
    rcases ht.lt_or_eq with ht | rfl
    · refine hb1 (((1 / t : ℝ) : ℂ) • (m + ((-c : ℝ) : ℂ) • 1)) ?_ (((1 / t : ℝ) : ℂ) • k) ?_ ?_
      · exact cone_real_smul (by positivity) hmc
      · rw [star_real_smul, hk, smul_neg]
      · rw [← smul_add, ← htb, smul_smul, ← Complex.ofReal_mul, one_div,
          inv_mul_cancel₀ ht.ne', Complex.ofReal_one, one_smul]
    · rw [Complex.ofReal_zero, zero_smul] at htb
      refine hneg (((1 / -c : ℝ) : ℂ) • m) (cone_real_smul (by
        rw [one_div]; exact inv_nonneg.mpr (by linarith)) hm) (((1 / -c : ℝ) : ℂ) • k) ?_ ?_
      · rw [star_real_smul, hk, smul_neg]
      · have hc0 : -c ≠ 0 := by linarith
        have : m + k = -(((-c : ℝ) : ℂ) • (1 : Alg X Y A B)) := by
          rw [eq_neg_iff_add_eq_zero, add_right_comm, htb]
        rw [← smul_add, this, smul_neg, smul_smul, ← Complex.ofReal_mul, one_div,
          inv_mul_cancel₀ hc0, Complex.ofReal_one, one_smul]
  have hdense : ∀ y, ∃ x : f₀.domain, (x : Alg X Y A B) + y ∈ sepConvexCone b := by
    intro y
    obtain ⟨hsa, hsk, hdec⟩ := sa_skew_decomp y
    obtain ⟨N, hN, -⟩ := exists_orderUnit hsa
    refine ⟨⟨N • 1, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self 1)⟩, ?_⟩
    refine ⟨_, hN, _, hsk, 0, le_rfl, ?_⟩
    show N • (1 : Alg X Y A B) + y = _
    rw [real_smul_eq, Complex.ofReal_zero, zero_smul, sub_zero, add_assoc, ← hdec]
  obtain ⟨g, hgf, hg⟩ := riesz_extension (sepConvexCone b) f₀ hnn hdense
  have hcone : ∀ m ∈ cone X Y A B, 0 ≤ g m := fun m hm =>
    hg m ⟨m, hm, 0, by rw [star_zero, neg_zero], 0, le_rfl, by simp⟩
  have hskew : ∀ k, star k = -k → 0 ≤ g k := fun k hk =>
    hg k ⟨0, zero_mem_cone, k, hk, 0, le_rfl, by simp⟩
  refine ⟨g, hcone, fun k hk => le_antisymm ?_ (hskew k hk), ?_, ?_⟩
  · have := hskew (-k) (by rw [star_neg, hk])
    rw [map_neg] at this; linarith
  · have := hgf ⟨1, Submodule.mem_span_singleton_self 1⟩
    rw [this]
    exact LinearPMap.mkSpanSingleton_apply ℝ h1 1
  · have := hg (-b) ⟨0, zero_mem_cone, 0, by rw [star_zero, neg_zero], 1, zero_le_one,
      by simp⟩
    rw [map_neg] at this; linarith

end NPA
end MIPStar
