import Connes.I3322.Value

/-!
# Two partitions

Tent functions of mesh `1/n` for the general case and a partition into points for operators with
finite spectrum.
-/

namespace MIPStar.I3322

open Finset

noncomputable section

/-- The tent of width one. -/
def tent (u : ℝ) : ℝ := max 0 (1 - |u|)

theorem tent_nonneg (u : ℝ) : 0 ≤ tent u := le_max_left _ _

theorem tent_neg (u : ℝ) : tent (-u) = tent u := by simp [tent]

theorem tent_eq_zero {u : ℝ} (h : 1 ≤ |u|) : tent u = 0 := max_eq_left (by linarith)

theorem continuous_tent : Continuous tent := by unfold tent; fun_prop

theorem sum_tent (n : ℕ) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ n) :
    ∑ k ∈ range (n + 1), tent (u - k) = 1 := by
  induction n with
  | zero =>
    have : u = 0 := le_antisymm (by simpa using h1) h0
    simp [this, tent]
  | succ n ih =>
    rw [sum_range_succ]
    rcases le_total u n with h | h
    · rw [ih h, tent_eq_zero, add_zero]
      push_cast
      rw [abs_of_nonpos (by linarith)]; linarith
    · push_cast at h1
      rw [sum_range_succ, sum_eq_zero, zero_add]
      · push_cast
        rw [tent, tent, abs_of_nonneg (by linarith), abs_of_nonpos (by linarith),
          max_eq_right (by linarith), max_eq_right (by linarith)]
        ring
      · intro k hk
        have : (k : ℝ) + 1 ≤ n := by exact_mod_cast mem_range.1 hk
        rw [tent_eq_zero]
        rw [abs_of_nonneg (by linarith)]; linarith

/-- Tent functions centred at the multiples of `1/n`. -/
def tents (n : ℕ) (hn : 0 < n) : Part (Set.Icc (-1) 1) (1 / n) (Fin (2 * n + 1)) where
  x k := ((k : ℕ) - n : ℝ) / n
  strict a b h := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have : ((a : ℕ) : ℝ) < (b : ℕ) := by exact_mod_cast h
    exact div_lt_div_of_pos_right (by linarith) hn'
  mem k := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h : ((k : ℕ) : ℝ) ≤ 2 * n := by exact_mod_cast Nat.lt_succ_iff.1 k.2
    have h' : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
    exact ⟨by rw [le_div_iff₀ hn']; linarith, by rw [div_le_iff₀ hn']; linarith⟩
  f k z := √(tent (n * z + n - (k : ℕ)))
  cont k := Real.continuous_sqrt.comp (continuous_tent.comp (by fun_prop))
  sum_sq z hz := by
    simp only [Real.sq_sqrt (tent_nonneg _)]
    rw [Fin.sum_univ_eq_sum_range fun k : ℕ => tent (n * z + n - k)]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    refine sum_tent _ (by nlinarith [hz.1]) (by push_cast; nlinarith [hz.2])
  near k z _ hf := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h : |n * z + n - (k : ℕ)| < 1 := by
      by_contra h
      exact hf (by rw [tent_eq_zero (not_lt.1 h), Real.sqrt_zero])
    have e : ((k : ℕ) - n : ℝ) / n - z = -(n * z + n - (k : ℕ)) / n := by field_simp; ring
    rw [e, abs_div, abs_neg, abs_of_pos hn']
    exact div_le_div_of_nonneg_right h.le hn'.le
  ν := Fin.rev
  invol := Fin.rev_rev
  x_ν k := by
    have h : (k : ℕ) ≤ 2 * n := Nat.lt_succ_iff.1 k.2
    rw [Fin.val_rev, show 2 * n + 1 - ((k : ℕ) + 1) = 2 * n - k by omega, Nat.cast_sub h]
    push_cast; ring
  f_ν k z := by
    have h : (k : ℕ) ≤ 2 * n := Nat.lt_succ_iff.1 k.2
    rw [Fin.val_rev, show 2 * n + 1 - ((k : ℕ) + 1) = 2 * n - k by omega, Nat.cast_sub h,
      ← tent_neg]
    congr 2; push_cast; ring

theorem exists_gap {T : Set ℝ} (hT : T.Finite) :
    ∃ δ > 0, ∀ a ∈ T, ∀ b ∈ T, a ≠ b → δ ≤ |a - b| := by
  have hf : (T.offDiag).Finite := hT.offDiag
  rcases (T.offDiag).eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun a ha b hb hab => ?_⟩
    have : (a, b) ∈ T.offDiag := ⟨ha, hb, hab⟩
    simp [h] at this
  · obtain ⟨p, hp, hm⟩ := Set.exists_min_image _ (fun p : ℝ × ℝ => |p.1 - p.2|) hf h
    exact ⟨|p.1 - p.2|, abs_pos.2 (sub_ne_zero.2 hp.2.2), fun a ha b hb hab =>
      hm (a, b) ⟨ha, hb, hab⟩⟩

theorem exists_points {T : Set ℝ} (hT : T.Finite) (hI : T ⊆ Set.Icc (-1) 1)
    (hs : ∀ z ∈ T, -z ∈ T) : ∃ (_ : Fintype T), ∃ P : Part T 0 T, ∀ k, P.x k ∈ T := by
  classical
  letI : Fintype T := hT.fintype
  obtain ⟨δ, hδ, hg⟩ := exists_gap hT
  have z0 (k z : T) (h : k ≠ z) : tent (((z : ℝ) - k) / δ) = 0 := by
    refine tent_eq_zero ?_
    rw [abs_div, abs_of_pos hδ, one_le_div hδ]
    exact hg _ z.2 _ k.2 fun h' => h (Subtype.ext h'.symm)
  exact ⟨inferInstance,
    { x := fun k => k
      strict := fun _ _ h => h
      mem := fun k => hI k.2
      f := fun k z => tent ((z - k) / δ)
      cont := fun k => continuous_tent.comp (by fun_prop)
      sum_sq := fun z hz => by
        rw [sum_eq_single (⟨z, hz⟩ : T)]
        · simp [tent]
        · intro k _ hk
          rw [z0 k ⟨z, hz⟩ hk]; norm_num
        · simp
      near := fun k z hz hf => by
        by_cases h : k = ⟨z, hz⟩
        · simp [h]
        · exact absurd (z0 k ⟨z, hz⟩ h) hf
      ν := fun k => ⟨-k, hs _ k.2⟩
      invol := fun k => by simp
      x_ν := fun k => rfl
      f_ν := fun k z => by
        rw [← tent_neg]; congr 1; ring }, fun k => k.2⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ψ : H} {a b : Fin 3 → H →L[ℂ] H}

/-- Any bound for decreasing chains with labels in `[-1,1]` bounds the value. -/
theorem Refl.val_le (R : Refl ψ a b) {m : ℝ} (hm : 1 / 4 ≤ m)
    (hB : Bd (Cls (Set.Icc (-1) 1)) m) : val ψ a b ≤ m := by
  have h (n : ℕ) : val ψ a b ≤
      m + 3 * (1 / ((n : ℝ) + 1)) + √(2 * (1 / ((n : ℝ) + 1))) := by
    have := val_le_of_part R (tents (n + 1) n.succ_pos) subset_rfl (by positivity)
      (spec_subset (zz_norm R.a_sa R.a_sq)) (spec_subset (zz_norm R.b_sa R.b_sq)) subset_rfl hm hB
      (tents (n + 1) n.succ_pos).mem
    push_cast at this; exact this
  have t := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have l : Filter.Tendsto
      (fun n : ℕ => m + 3 * (1 / ((n : ℝ) + 1)) + √(2 * (1 / ((n : ℝ) + 1)))) Filter.atTop
      (nhds (m + 3 * 0 + √(2 * 0))) :=
    ((t.const_mul 3).const_add m).add
      ((Real.continuous_sqrt.tendsto _).comp (t.const_mul 2))
  have := ge_of_tendsto' l h
  simpa using this

/-- In finite dimension the labels may be taken from one finite set. -/
theorem Refl.val_le_finite [FiniteDimensional ℂ H] (R : Refl ψ a b) :
    ∃ T : Set ℝ, T.Finite ∧ T ⊆ Set.Icc (-1) 1 ∧
      ∀ m, 1 / 4 ≤ m → Bd (Cls T) m → val ψ a b ≤ m := by
  have fin (Z : H →L[ℂ] H) : (spectrum ℝ Z).Finite := by
    have h1 : (spectrum ℂ Z).Finite := by
      have := Module.End.finite_spectrum (K := ℂ) (Z : H →ₗ[ℂ] H)
      refine this.subset fun z hz hu => hz ?_
      obtain ⟨u, hu⟩ := hu
      refine ⟨⟨algebraMap ℂ (H →L[ℂ] H) z - Z, LinearMap.toContinuousLinearMap (u⁻¹).1, ?_, ?_⟩,
        rfl⟩
      · ext v
        have := LinearMap.congr_fun (u.mul_inv) v
        rw [hu] at this
        exact this
      · ext v
        have := LinearMap.congr_fun (u.inv_mul) v
        rw [hu] at this
        exact this
    rw [← spectrum.preimage_algebraMap (R := ℝ) ℂ]
    exact h1.preimage (FaithfulSMul.algebraMap_injective ℝ ℂ).injOn
  set S := spectrum ℝ (zz a) ∪ spectrum ℝ (zz b)
  have hS : S.Finite := (fin _).union (fin _)
  have hSI : S ⊆ Set.Icc (-1) 1 := Set.union_subset
    (spec_subset (zz_norm R.a_sa R.a_sq)) (spec_subset (zz_norm R.b_sa R.b_sq))
  let T : Set ℝ := insert 0 (S ∪ Neg.neg ⁻¹' S)
  have hT : T.Finite := (hS.union (hS.preimage neg_injective.injOn)).insert 0
  have hTI : T ⊆ Set.Icc (-1) 1 := by
    rintro z (rfl | h | h)
    · norm_num
    · exact hSI h
    · have := hSI h; exact ⟨by linarith [this.2], by linarith [this.1]⟩
  have hs : ∀ z ∈ T, -z ∈ T := by
    rintro z (rfl | h | h)
    · simp [T]
    · exact Or.inr (Or.inr (by simpa using h))
    · exact Or.inr (Or.inl h)
  refine ⟨T, hT, hTI, fun m hm hB => ?_⟩
  obtain ⟨_, P, hP⟩ := exists_points hT hTI hs
  haveI : Nonempty T := ⟨⟨0, Or.inl rfl⟩⟩
  have := val_le_of_part R P hTI le_rfl
    (fun z h => Or.inr (Or.inl (Or.inl h))) (fun z h => Or.inr (Or.inl (Or.inr h))) hTI hm hB hP
  simpa using this

end

end MIPStar.I3322
