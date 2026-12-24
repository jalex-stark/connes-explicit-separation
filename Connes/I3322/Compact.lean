import Connes.I3322.Chain

/-!
# Suprema above `1/4` over decreasing chains are attained
-/

namespace MIPStar.I3322

open Filter Topology

noncomputable section

/-- Decreasing label sequences with labels in `X`. -/
def Cls (X : Set ℝ) : Set (ℤ → ℝ) := {c | Antitone c ∧ ∀ i, c i ∈ X}

/-- `m` bounds the value of every chain with labels in the class `C`. -/
def Bd (C : Set (ℤ → ℝ)) (m : ℝ) : Prop := ∀ c ∈ C, ∀ l, Sq l → Q c l ≤ m * N l

/-- The defect of the eigenvalue equation at site `j`. -/
def defect (m : ℝ) (c l : ℤ → ℝ) (j : ℤ) : ℝ :=
  (m - d (c (j - 1)) (c j)) * l j - s (c (j - 1)) / 2 * l (j - 1) - s (c j) / 2 * l (j + 1)

/-- Add `t` to the weight at `j`. -/
def bump (l : ℤ → ℝ) (j : ℤ) (t : ℝ) : ℤ → ℝ := fun i => l i + if i = j then t else 0

theorem bump_self (l : ℤ → ℝ) (j : ℤ) (t : ℝ) : bump l j t j = l j + t := by simp [bump]

theorem bump_of_ne (l : ℤ → ℝ) {j i : ℤ} (t : ℝ) (h : i ≠ j) : bump l j t i = l i := by
  simp [bump, h]

theorem summable_of_finite_change {f g : ℤ → ℝ} (hf : Summable f) (t : Finset ℤ)
    (h : ∀ i ∉ t, g i = f i) : Summable g :=
  hf.congr_cofinite (Filter.eventually_cofinite.2 (t.finite_toSet.subset fun i hi => by
    by_contra h'; exact hi (h i h').symm))

theorem tsum_finite_change {f g : ℤ → ℝ} (hf : Summable f) (t : Finset ℤ)
    (h : ∀ i ∉ t, g i = f i) : ∑' i, g i = ∑' i, f i + ∑ i ∈ t, (g i - f i) := by
  have hg := summable_of_finite_change hf t h
  have e : ∑' i, (g i - f i) = ∑ i ∈ t, (g i - f i) :=
    tsum_eq_sum fun i hi => sub_eq_zero.2 (h i hi)
  rw [← e, hg.tsum_sub hf]
  ring

theorem Sq.bump {l : ℤ → ℝ} (h : Sq l) (j : ℤ) (t : ℝ) : Sq (bump l j t) :=
  summable_of_finite_change h {j} fun i hi => by
    rw [bump_of_ne l t (by simpa using hi)]

theorem form_bump (m : ℝ) {c l : ℤ → ℝ} (hc : Lab c) (hl : Sq l) (j : ℤ) (t : ℝ) :
    m * N (bump l j t) - Q c (bump l j t) =
      m * N l - Q c l + 2 * t * defect m c l j + t ^ 2 * (m - d (c (j - 1)) (c j)) := by
  have hN : N (bump l j t) = N l + ((l j + t) ^ 2 - l j ^ 2) := by
    unfold N
    rw [tsum_finite_change hl {j} fun i hi => by rw [bump_of_ne l t (by simpa using hi)]]
    simp [bump_self]
  have hQ : Q c (bump l j t) = Q c l + ((q c (bump l j t) (j - 1) - q c l (j - 1)) +
      (q c (bump l j t) j - q c l j)) := by
    unfold Q
    rw [tsum_finite_change (summable_q hc hl) {j - 1, j} fun i hi => ?_,
      Finset.sum_pair (by omega)]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rw [q, q, bump_of_ne l t hi.2, bump_of_ne l t (by omega)]
  rw [hN, hQ]
  simp only [q]
  rw [sub_add_cancel, bump_self, bump_of_ne l t (show j - 1 ≠ j by omega),
    bump_of_ne l t (show j + 1 ≠ j by omega), defect]
  ring

/-- Weights that satisfy the eigenvalue equation have value exactly `m`. -/
theorem Q_eq_of_defect {m : ℝ} {c l : ℤ → ℝ} (hc : Lab c) (hl : Sq l)
    (h : ∀ j, defect m c l j = 0) : Q c l = m * N l := by
  have bd (i : ℤ) : |d (c (i - 1)) (c i)| ≤ 3 := by
    rw [abs_le]; exact ⟨d_ge (hc _) (hc _), by linarith [d_nonpos (hc (i - 1)) (hc i)]⟩
  have S0 := hl.mul_bdd bd
  have S1 : Summable fun i => s (c i) * (l i * l (i + 1)) :=
    ((summable_q hc hl).sub S0).congr fun i => by simp [q]
  have S2 : Summable fun i => s (c (i - 1)) * (l (i - 1) * l i) := by
    refine ((Equiv.subRight (1 : ℤ)).summable_iff.mpr S1).congr fun i => ?_
    simp
  have e : (∑' i, s (c (i - 1)) * (l (i - 1) * l i)) = ∑' i, s (c i) * (l i * l (i + 1)) := by
    rw [← (Equiv.subRight (1 : ℤ)).tsum_eq fun i => s (c i) * (l i * l (i + 1))]
    simp
  have k : m * N l = ∑' i, (d (c (i - 1)) (c i) * l i ^ 2 +
      (s (c (i - 1)) * (l (i - 1) * l i) + s (c i) * (l i * l (i + 1))) / 2) := by
    unfold N
    rw [← tsum_mul_left]
    refine tsum_congr fun i => ?_
    have := h i
    unfold defect at this
    linear_combination l i * this
  rw [k, S0.tsum_add ((S2.add S1).div_const 2), tsum_div_const, S2.tsum_add S1, e,
    show Q c l = _ from S0.tsum_add S1]
  ring

/-- For a maximiser over the weights the eigenvalue equation holds. -/
theorem defect_eq_zero {m : ℝ} {c l : ℤ → ℝ} (hc : Lab c) (hl : Sq l) (hm : Bd {c} m)
    (h : Q c l = m * N l) (j : ℤ) : defect m c l j = 0 := by
  by_contra h0
  set r := defect m c l j
  set k := m - d (c (j - 1)) (c j)
  have key (t : ℝ) : 0 ≤ 2 * t * r + t ^ 2 * k := by
    have h1 := form_bump m hc hl j t
    have h2 := hm c rfl _ (hl.bump j t)
    linarith
  have hK : 0 < |k| + 1 := by positivity
  have := key (-r / (|k| + 1))
  have e : 2 * (-r / (|k| + 1)) * r + (-r / (|k| + 1)) ^ 2 * k
      = r ^ 2 / (|k| + 1) ^ 2 * (k - 2 * (|k| + 1)) := by
    field_simp; ring
  rw [e] at this
  have h3 : 0 < r ^ 2 / (|k| + 1) ^ 2 := by positivity
  nlinarith [le_abs_self k, abs_nonneg k]

theorem Cls.lab {X : Set ℝ} (hX : X ⊆ Set.Icc (-1) 1) {c : ℤ → ℝ} (h : c ∈ Cls X) : Lab c :=
  fun i => hX (h.2 i)

/-- Compactness: a supremum above `1/4` over decreasing chains is attained. -/
theorem attained {X : Set ℝ} (hX : X ⊆ Set.Icc (-1) 1) (hcl : IsClosed X) {m : ℝ}
    (hm : 1 / 4 < m) (hB : Bd (Cls X) m)
    (hs : ∀ ε > 0, ∃ c ∈ Cls X, ∃ l, Sq l ∧ N l = 1 ∧ m - ε < Q c l) :
    ∃ c ∈ Cls X, ∃ l, Sq l ∧ (∀ i, 0 ≤ l i) ∧ 0 < N l ∧ Q c l = m * N l := by
  set M := (m - 1 / 4) / 2 with hM
  have hM0 : 0 < M := by linarith
  have step (k : ℕ) : ∃ c ∈ Cls X, ∃ l, Sq l ∧ (∀ i, 0 ≤ l i) ∧ N l = 1 ∧
      m - M / (k + 1) < Q c l ∧ M ≤ l 0 ^ 2 := by
    obtain ⟨c, hc, l, hl, hN, hQ⟩ := hs (M / (k + 1)) (by positivity)
    have hk : M / (k + 1) ≤ M := div_le_self hM0.le (by linarith [k.cast_nonneg (α := ℝ)])
    have hla : Sq fun i => |l i| := by simpa [Sq, sq_abs] using hl
    obtain ⟨j, hj⟩ : ∃ j, M < l j ^ 2 := by
      by_contra h
      push_neg at h
      have := Q_le_of_antitone (Cls.lab hX hc) hl hc.1 h
      rw [hN] at this
      linarith
    refine ⟨fun i => c (i + j), ⟨fun a b h => hc.1 (by omega), fun i => hc.2 _⟩,
      fun i => |l (i + j)|, hla.shift j, fun _ => abs_nonneg _, ?_, ?_, ?_⟩
    · rw [← hN]; simp only [N, sq_abs]; exact N_shift l j
    · rw [Q_shift c (fun i => |l i|) j]
      exact hQ.trans_le (Q_abs (Cls.lab hX hc) hl)
    · simpa using hj.le
  choose c hc l hl hl0 hN hQ hz using step
  have hle (k : ℕ) (i : ℤ) : l k i ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hl0 k i, by nlinarith [le_N (hl k) i, hN k, hl0 k i]⟩
  have K : IsCompact ((Set.univ.pi fun _ : ℤ => Set.Icc (-1 : ℝ) 1) ×ˢ
      (Set.univ.pi fun _ : ℤ => Set.Icc (0 : ℝ) 1)) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)
  obtain ⟨⟨c', l'⟩, -, φ, hφ, hlim⟩ := K.tendsto_subseq (x := fun k => (c k, l k))
    fun k => ⟨fun i _ => Cls.lab hX (hc k) i, fun i _ => hle k i⟩
  have lc (i : ℤ) : Tendsto (fun k => c (φ k) i) atTop (𝓝 (c' i)) :=
    ((continuous_apply i).comp continuous_fst).tendsto (c', l') |>.comp hlim
  have ll (i : ℤ) : Tendsto (fun k => l (φ k) i) atTop (𝓝 (l' i)) :=
    ((continuous_apply i).comp continuous_snd).tendsto (c', l') |>.comp hlim
  have hc' : c' ∈ Cls X :=
    ⟨fun a b h => le_of_tendsto_of_tendsto' (lc b) (lc a) fun k => (hc (φ k)).1 h,
      fun i => hcl.mem_of_tendsto (lc i) (Eventually.of_forall fun k => (hc (φ k)).2 i)⟩
  have hl' : Sq l' := by
    refine summable_of_sum_le (c := 1) (fun i => sq_nonneg _) fun u => ?_
    refine le_of_tendsto (tendsto_finset_sum u fun i _ => (ll i).pow 2)
      (Eventually.of_forall fun k => ?_)
    rw [← hN (φ k)]
    exact (hl (φ k)).sum_le_tsum u fun _ _ => sq_nonneg _
  have hpos : 0 < N l' := by
    refine N_pos hl' (i := 0) ?_
    have := ge_of_tendsto' ((ll 0).pow 2) fun k => hz (φ k)
    intro h; rw [h] at this; norm_num at this; linarith
  refine ⟨c', hc', l', hl', fun i => ge_of_tendsto' (ll i) fun k => hl0 (φ k) i, hpos,
    Q_eq_of_defect (Cls.lab hX hc') hl' fun j => ?_⟩
  -- the limit of the quadratic inequality
  have ld : Tendsto (fun k => m - d (c (φ k) (j - 1)) (c (φ k) j)) atTop
      (𝓝 (m - d (c' (j - 1)) (c' j))) := by
    unfold d
    exact tendsto_const_nhds.sub ((((lc _).mul (lc _)).add
      (((lc _).sub (lc _)).div_const 2)).sub tendsto_const_nhds)
  have ls (i : ℤ) : Tendsto (fun k => s (c (φ k) i)) atTop (𝓝 (s (c' i))) :=
    (continuous_s.tendsto _).comp (lc i)
  have lr : Tendsto (fun k => defect m (c (φ k)) (l (φ k)) j) atTop (𝓝 (defect m c' l' j)) := by
    unfold defect
    exact ((ld.mul (ll _)).sub (((ls _).div_const 2).mul (ll _))).sub
      (((ls _).div_const 2).mul (ll _))
  have le : Tendsto (fun k : ℕ => M / ((φ k : ℕ) + 1 : ℝ)) atTop (𝓝 0) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat M).comp
      ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop)
    refine this.congr fun k => by simp
  have key (t : ℝ) : 0 ≤ 2 * t * defect m c' l' j + t ^ 2 * (m - d (c' (j - 1)) (c' j)) := by
    have := (le.add ((tendsto_const_nhds (x := 2 * t)).mul lr)).add
      ((tendsto_const_nhds (x := t ^ 2)).mul ld)
    rw [zero_add] at this
    refine ge_of_tendsto' this fun k => ?_
    have h1 := form_bump m (Cls.lab hX (hc (φ k))) (hl (φ k)) j t
    have h2 := hB _ (hc (φ k)) _ ((hl (φ k)).bump j t)
    have h3 := hQ (φ k)
    rw [hN] at h1
    linarith
  by_contra h0
  set r := defect m c' l' j
  set k := m - d (c' (j - 1)) (c' j)
  have := key (-r / (|k| + 1))
  have e : 2 * (-r / (|k| + 1)) * r + (-r / (|k| + 1)) ^ 2 * k
      = r ^ 2 / (|k| + 1) ^ 2 * (k - 2 * (|k| + 1)) := by
    field_simp; ring
  rw [e] at this
  have h3 : 0 < r ^ 2 / (|k| + 1) ^ 2 := by positivity
  nlinarith [le_abs_self k, abs_nonneg k]

end

end MIPStar.I3322
