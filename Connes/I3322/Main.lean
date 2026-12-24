import Connes.I3322.Strategy
import Connes.I3322.Rigid

/-!
# The quantum value of `I₃₃₂₂` is attained, but only in infinite dimension

See `main` for the statement. The proof is written out in `paper/i3322/i3322.tex`.
-/

namespace MIPStar.I3322

open Finset Filter Topology

noncomputable section

/-! ### A chain with value above `1/4` -/

/-- Labels of a chain with 29 sites. -/
def wc (i : ℤ) : ℝ :=
  if i ≤ 0 then 1 else if i ≤ 12 then 15 / 17 else if i ≤ 13 then 171 / 221 else
  if i ≤ 14 then 5 / 13 else if i ≤ 15 then -(5 / 13) else if i ≤ 16 then -(171 / 221) else
  if i ≤ 28 then -(15 / 17) else -1

/-- Weights of a chain with 29 sites. -/
def wl (i : ℤ) : ℝ :=
  if i ≤ 0 then 0 else if i ≤ 13 then i + 1 else if i ≤ 14 then 13 else if i ≤ 15 then 12 else
  if i ≤ 16 then 13 else if i ≤ 29 then 31 - i else 0

theorem step_antitone {f : ℤ → ℝ} (a : ℤ) {u : ℝ} (hf : Antitone f) (h : ∀ i, f i ≤ u) :
    Antitone fun i => if i ≤ a then u else f i := by
  intro i j hij
  dsimp only
  split_ifs with h1 h2
  · exact le_rfl
  · omega
  · exact h j
  · exact hf hij

theorem wc_mem : wc ∈ Cls (Set.Icc (-1) 1) := by
  constructor
  · unfold wc
    refine step_antitone _ (step_antitone _ (step_antitone _ (step_antitone _ (step_antitone _
      (step_antitone _ (step_antitone _ antitone_const ?_) ?_) ?_) ?_) ?_) ?_) ?_ <;>
    · intro i
      dsimp only
      try split_ifs
      all_goals norm_num
  · intro i
    unfold wc
    split_ifs <;> norm_num

theorem s_eq {c t : ℝ} (ht : 0 ≤ t) (h : 1 - c ^ 2 = t ^ 2) : s c = t := by
  rw [s, h, Real.sqrt_sq ht]

/-- The sites `1, …, 29`. -/
def sites : Finset ℤ := (range 29).map ⟨fun k : ℕ => (k : ℤ) + 1, fun a b h => by simpa using h⟩

theorem wl_off {i : ℤ} (h : i ∉ sites) : wl i = 0 := by
  have : i ≤ 0 ∨ 29 < i := by
    by_contra h'
    push_neg at h'
    refine h (mem_map.2 ⟨(i - 1).toNat, mem_range.2 (by omega), ?_⟩)
    change ((i - 1).toNat : ℤ) + 1 = i
    omega
  unfold wl
  split_ifs <;> first | rfl | omega

theorem wl_sq : Sq wl := summable_of_ne_finset_zero (s := sites) fun i hi => by simp [wl_off hi]

theorem N_wl : N wl = 2510 := by
  rw [N, tsum_eq_sum (s := sites) fun i hi => by simp [wl_off hi], sites, sum_map]
  simp only [Function.Embedding.coeFn_mk, sum_range_succ, sum_range_zero, wl]
  norm_num

theorem Q_wl : 1 / 4 * N wl < Q wc wl := by
  have s0 : s 1 = 0 := s_eq le_rfl (by norm_num)
  have s1 : s (15 / 17) = 8 / 17 := s_eq (by norm_num) (by norm_num)
  have s2 : s (171 / 221) = 140 / 221 := s_eq (by norm_num) (by norm_num)
  have s3 : s (5 / 13) = 12 / 13 := s_eq (by norm_num) (by norm_num)
  rw [N_wl, Q, tsum_eq_sum (s := sites) fun i hi => by simp [q, wl_off hi], sites, sum_map]
  simp only [Function.Embedding.coeFn_mk, sum_range_succ, sum_range_zero, q, wl, wc]
  norm_num [s_neg, s0, s1, s2, s3, d]

/-! ### The value -/

/-- The values of normalised decreasing chains. -/
def vals : Set ℝ := {v | ∃ c ∈ Cls (Set.Icc (-1) 1), ∃ l, Sq l ∧ N l = 1 ∧ Q c l = v}

/-- The quantum value of `I₃₃₂₂`. -/
def β : ℝ := sSup vals

theorem normalise {l : ℤ → ℝ} (hl : Sq l) (h : 0 < N l) :
    Sq (fun i => (√(N l))⁻¹ * l i) ∧ N (fun i => (√(N l))⁻¹ * l i) = 1 ∧
      ∀ c, Q c (fun i => (√(N l))⁻¹ * l i) = Q c l / N l := by
  have e : (√(N l))⁻¹ ^ 2 = (N l)⁻¹ := by rw [inv_pow, Real.sq_sqrt h.le]
  refine ⟨?_, ?_, fun c => ?_⟩
  · exact (hl.mul_left ((√(N l))⁻¹ ^ 2)).congr fun i => by ring
  · rw [N_smul, e, inv_mul_cancel₀ h.ne']
  · rw [Q_smul, e]; ring

theorem bd_of_unit {C : Set (ℤ → ℝ)} {m : ℝ}
    (h : ∀ c ∈ C, ∀ l, Sq l → N l = 1 → Q c l ≤ m) : Bd C m := by
  intro c hc l hl
  rcases (N_nonneg l).eq_or_lt with h0 | h0
  · have z (i) : l i = 0 := by
      have := le_N hl i
      rw [← h0] at this
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
    have : Q c l = 0 := by unfold Q q; simp [z]
    rw [this, ← h0, mul_zero]
  · obtain ⟨h1, h2, h3⟩ := normalise hl h0
    have := h c hc _ h1 h2
    rwa [h3, div_le_iff₀ h0] at this

theorem vals_bdd : BddAbove vals := by
  refine ⟨31 / 100, ?_⟩
  rintro _ ⟨c, hc, l, hl, hN, rfl⟩
  have := Q_le (Cls.lab subset_rfl hc) hl
  rwa [hN, mul_one] at this

theorem bd_β : Bd (Cls (Set.Icc (-1) 1)) β :=
  bd_of_unit fun c hc l hl hN => le_csSup vals_bdd ⟨c, hc, l, hl, hN, rfl⟩

theorem β_gt : 1 / 4 < β := by
  have h0 : 0 < N wl := by rw [N_wl]; norm_num
  have := bd_β wc wc_mem wl wl_sq
  exact lt_of_mul_lt_mul_right (Q_wl.trans_le this) h0.le

theorem vals_nonempty : vals.Nonempty := by
  have h0 : 0 < N wl := by rw [N_wl]; norm_num
  obtain ⟨h1, h2, _⟩ := normalise wl_sq h0
  exact ⟨_, wc, wc_mem, _, h1, h2, rfl⟩

theorem β_le : β ≤ 31 / 100 := by
  refine csSup_le vals_nonempty ?_
  rintro _ ⟨c, hc, l, hl, hN, rfl⟩
  have := Q_le (Cls.lab subset_rfl hc) hl
  rwa [hN, mul_one] at this

/-- Every commuting-operator strategy has value at most `β`. -/
theorem co_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : CoStrategy (Fin 3) (Fin 3) Bool Bool H) : bell S.corr ≤ β :=
  bell_co_le S β_gt.le bd_β

/-- `β` also bounds chains whose labels are not monotone. -/
theorem bd_lab : Bd {c | Lab c} β := bd_of_unit fun c hc l hl hN => by
  obtain ⟨S, hS⟩ := chain_spatial hc hl hN
  rw [← hS, ← S.corr_toCo]
  exact co_le _

theorem exists_spatial :
    ∃ S : SpatialStrategy (Fin 3) (Fin 3) Bool Bool L2 L2, bell S.corr = β := by
  obtain ⟨c, hc, l, hl, _, h0, he⟩ := attained subset_rfl isClosed_Icc β_gt bd_β fun ε hε => by
    obtain ⟨_, ⟨c, hc, l, hl, hN, rfl⟩, h⟩ := exists_lt_of_lt_csSup vals_nonempty
      (show β - ε < sSup vals from sub_lt_self _ hε)
    exact ⟨c, hc, l, hl, hN, h⟩
  obtain ⟨h1, h2, h3⟩ := normalise hl h0
  obtain ⟨S, hS⟩ := chain_spatial (Cls.lab subset_rfl hc) h1 h2
  exact ⟨S, by rw [hS, h3, he, mul_div_cancel_right₀ _ h0.ne']⟩

/-- Every finite-dimensional strategy has value strictly below `β`. -/
theorem finite_lt {ιA ιB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (S : QStrategy (Fin 3) (Fin 3) Bool Bool ιA ιB) : bell S.corr < β := by
  rw [← S.corr_toCo]
  obtain ⟨T, hT, hTI, hle⟩ := bell_co_le_finite S.toCo
  by_cases h : ∀ ε > 0, ∃ c ∈ Cls T, ∃ l, Sq l ∧ N l = 1 ∧ β - ε < Q c l
  · exfalso
    have hB : Bd (Cls T) β := fun c hc => bd_β c ⟨hc.1, fun i => hTI (hc.2 i)⟩
    obtain ⟨c, hc, l, hl, hl0, h0, he⟩ := attained hTI hT.isClosed β_gt hB h
    have M : Maxi β c l := ⟨bd_lab, Cls.lab hTI hc, hl, hl0, he⟩
    exact M.infinite β_gt β_le h0 hc.1 (hT.subset (Set.range_subset_iff.2 hc.2))
  · push_neg at h
    obtain ⟨ε, hε, h⟩ := h
    refine (hle (max (1 / 4) (β - ε)) (le_max_left _ _) (bd_of_unit fun c hc l hl hN =>
      (h c hc l hl hN).trans (le_max_right _ _))).trans_lt ?_
    exact max_lt β_gt (sub_lt_self _ hε)

/-- Cutting off the weights changes the value of a chain by an arbitrarily small amount. -/
theorem exists_cut {c l : ℤ → ℝ} (hc : Lab c) (hl : Sq l) {b : ℝ} (hb : b * N l < Q c l) :
    ∃ (W : Finset ℤ) (l' : ℤ → ℝ), (∀ i ∉ W, l' i = 0) ∧ N l' = 1 ∧ b < Q c l' := by
  let t : ℕ → ℤ → ℝ := fun n i => if i ∈ Icc (-(n : ℤ)) n then l i else 0
  have ev (i : ℤ) : ∀ᶠ n in atTop, t n i = l i := by
    filter_upwards [eventually_ge_atTop i.natAbs] with n hn
    exact if_pos (mem_Icc.2 ⟨by omega, by omega⟩)
  have le (n i) : t n i ^ 2 ≤ l i ^ 2 := by
    simp only [t]; split_ifs
    · exact le_rfl
    · simpa using sq_nonneg (l i)
  have h1 : Tendsto (fun n => N (t n)) atTop (𝓝 (N l)) := by
    refine tendsto_tsum_of_dominated_convergence hl (fun i => ?_) (.of_forall fun n i => ?_)
    · exact tendsto_const_nhds.congr' ((ev i).mono fun n h => by simp only [h])
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact le n i
  have h2 : Tendsto (fun n => Q c (t n)) atTop (𝓝 (Q c l)) := by
    refine tendsto_tsum_of_dominated_convergence ((hl.mul_left 4).add (hl.shift 1)) (fun i => ?_)
      (.of_forall fun n i => ?_)
    · exact tendsto_const_nhds.congr' (((ev i).and (ev (i + 1))).mono fun n h => by
        simp only [q, h.1, h.2])
    · refine (q_abs_le hc (t n) i).trans ?_
      have := le n i
      have := le n (i + 1)
      linarith
  have h3 : Tendsto (fun n => Q c (t n) - b * N (t n)) atTop (𝓝 (Q c l - b * N l)) :=
    h2.sub (h1.const_mul b)
  have pos : 0 < N l := by
    rcases (N_nonneg l).eq_or_lt with h0 | h0
    · have := Q_le hc hl
      rw [← h0] at this hb
      linarith
    · exact h0
  obtain ⟨n, hn, hn'⟩ :=
    ((h3.eventually (lt_mem_nhds (sub_pos.2 hb))).and (h1.eventually (lt_mem_nhds pos))).exists
  have ts : Sq (t n) := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (le n) hl
  obtain ⟨_, k2, k3⟩ := normalise ts hn'
  refine ⟨Icc (-(n : ℤ)) n, _, fun i hi => ?_, k2, ?_⟩
  · simp only [t, if_neg hi, mul_zero]
  · rw [k3, lt_div_iff₀ hn']; linarith

/-- Finite-dimensional strategies come arbitrarily close to `β`. -/
theorem exists_finite_gt {b : ℝ} (hb : b < β) :
    ∃ p ∈ Tsirelson.q (Fin 3) (Fin 3) Bool Bool, b < bell p := by
  obtain ⟨_, ⟨c, hc, l, hl, hN, rfl⟩, h⟩ := exists_lt_of_lt_csSup vals_nonempty hb
  obtain ⟨W, l', hW, hN', h'⟩ :=
    exists_cut (Cls.lab subset_rfl hc) hl (b := b) (by rwa [hN, mul_one])
  obtain ⟨S, hS⟩ := chain_finite (Cls.lab subset_rfl hc) W hW hN'
  exact ⟨S.corr, ⟨W, W, inferInstance, inferInstance, inferInstance, inferInstance, S, rfl⟩,
    by rwa [hS]⟩

/-- **The maximal quantum value `β` of `I₃₃₂₂` needs infinite dimension.** It lies strictly
above `1/4`. It is the supremum over finite-dimensional strategies, none of which reaches it,
and the maximum over commuting-operator strategies. A strategy on `ℓ²(ℤ) ⊗ ℓ²(ℤ)` attains it. -/
theorem main : 1 / 4 < β ∧ β ≤ 31 / 100 ∧
    IsLUB (bell '' Tsirelson.q (Fin 3) (Fin 3) Bool Bool) β ∧
    (∀ p ∈ Tsirelson.q (Fin 3) (Fin 3) Bool Bool, bell p < β) ∧
    IsGreatest (bell '' Tsirelson.qc (Fin 3) (Fin 3) Bool Bool) β ∧
    ∃ S : SpatialStrategy (Fin 3) (Fin 3) Bool Bool L2 L2, bell S.corr = β := by
  have lt : ∀ p ∈ Tsirelson.q (Fin 3) (Fin 3) Bool Bool, bell p < β := by
    rintro _ ⟨_, _, _, _, _, _, S, rfl⟩
    exact finite_lt S
  obtain ⟨S, hS⟩ := exists_spatial
  refine ⟨β_gt, β_le, ⟨?_, fun b hb => ?_⟩, lt, ⟨⟨S.corr, ?_, hS⟩, ?_⟩, S, hS⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (lt p hp).le
  · by_contra h
    obtain ⟨p, hp, h'⟩ := exists_finite_gt (not_le.1 h)
    exact absurd (hb ⟨p, hp, rfl⟩) (not_le.2 h')
  · exact ⟨_, _, _, _, S.toCo, S.corr_toCo⟩
  · rintro _ ⟨_, ⟨_, _, _, _, S, rfl⟩, rfl⟩
    exact co_le S

/-- Three questions and two answers per player already give a set of finite-dimensional
correlations that is not closed. -/
theorem not_isClosed_q : ¬ IsClosed (Tsirelson.q (Fin 3) (Fin 3) Bool Bool) := by
  intro h
  have sub : Tsirelson.q (Fin 3) (Fin 3) Bool Bool ⊆ Tsirelson.qc (Fin 3) (Fin 3) Bool Bool :=
    subset_closure.trans Tsirelson.qa_subset_qc
  have K := Tsirelson.isCompact_qc.of_isClosed_subset h sub
  obtain ⟨p, hp, _⟩ := exists_finite_gt (sub_one_lt β)
  have hb : Continuous bell := by unfold bell; fun_prop
  obtain ⟨p, hp, hm⟩ := K.exists_isMaxOn ⟨p, hp⟩ hb.continuousOn
  obtain ⟨_, _, _, lt, _⟩ := main
  obtain ⟨p', hp', h'⟩ := exists_finite_gt (lt p hp)
  exact absurd (hm hp') (not_le.2 h')

end

end MIPStar.I3322
