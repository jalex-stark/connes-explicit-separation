import Connes.I3322.Compact

/-!
# A maximiser among all chains has infinitely many labels

The weights of a maximiser vanish nowhere, and each label is determined by its two neighbours.
If the labels are constant far to the left, these relations make them constant everywhere, and
then the value is at most `1/4`. This is the argument of Connor (*Maximal I₃₃₂₂ Violation Requires
Infinite Local Dimension*, 2026); Pauwels (arXiv:2608.29734) has a similar one. The derivative
conditions are replaced by algebra.
-/

namespace MIPStar.I3322

open Filter Topology

noncomputable section

/-- A maximiser among all chains, with nonnegative weights. -/
structure Maxi (m : ℝ) (c l : ℤ → ℝ) : Prop where
  bd : Bd {c | Lab c} m
  lab : Lab c
  sq : Sq l
  nonneg : ∀ i, 0 ≤ l i
  eq : Q c l = m * N l

variable {m : ℝ} {c l : ℤ → ℝ}

theorem Maxi.reflect (h : Maxi m c l) : Maxi m (fun i => -c (-i)) fun i => l (1 - i) where
  bd := h.bd
  lab := h.lab.reflect
  sq := h.sq.reflect
  nonneg _ := h.nonneg _
  eq := by rw [Q_reflect h.lab h.sq, N_reflect, h.eq]

/-- Changing the labels and weights at finitely many sites cannot raise the value. -/
theorem Maxi.change (h : Maxi m c l) {c' l' : ℤ → ℝ} (hc' : Lab c') (t : Finset ℤ)
    (hl : ∀ i ∉ t, l' i = l i) (hq : ∀ i ∉ t, q c' l' i = q c l i) :
    ∑ i ∈ t, (q c' l' i - q c l i) ≤ m * ∑ i ∈ t, (l' i ^ 2 - l i ^ 2) := by
  have hs : Sq l' := summable_of_finite_change h.sq t fun i hi => by rw [hl i hi]
  have h1 := h.bd c' hc' l' hs
  have h2 : Q c' l' = Q c l + _ := tsum_finite_change (summable_q h.lab h.sq) t hq
  have h3 : N l' = N l + _ := tsum_finite_change h.sq t fun i hi => by rw [hl i hi]
  have := h.eq
  rw [h2, h3, mul_add] at h1
  linarith

/-- Cut a maximiser at a vanishing weight. -/
theorem Maxi.cut (h : Maxi m c l) {i : ℤ} (h0 : l (i + 1) = 0) :
    Maxi m c fun j => if j ≤ i then l j else 0 := by
  have h1 : Sq fun j => if j ≤ i then l j else 0 :=
    h.sq.of_nonneg_of_le (fun _ => sq_nonneg _) fun j => by
      dsimp only; split_ifs <;> simp [sq_nonneg]
  have h2 : Sq fun j => if j ≤ i then 0 else l j :=
    h.sq.of_nonneg_of_le (fun _ => sq_nonneg _) fun j => by
      dsimp only; split_ifs <;> simp [sq_nonneg]
  have eN : N l = N (fun j => if j ≤ i then l j else 0) + N fun j => if j ≤ i then 0 else l j := by
    unfold N
    rw [← h1.tsum_add h2]
    exact tsum_congr fun j => by dsimp only; split_ifs <;> simp
  have eQ : Q c l = Q c (fun j => if j ≤ i then l j else 0) +
      Q c fun j => if j ≤ i then 0 else l j := by
    unfold Q
    rw [← (summable_q h.lab h1).tsum_add (summable_q h.lab h2)]
    refine tsum_congr fun j => ?_
    unfold q
    rcases lt_trichotomy j i with hj | rfl | hj
    · simp [hj.le, show j + 1 ≤ i by omega]
    · simp [h0]
    · simp [show ¬ j ≤ i by omega, show ¬ j + 1 ≤ i by omega]
  refine ⟨h.bd, h.lab, h1, fun j => ?_, ?_⟩
  · dsimp only; split_ifs; exacts [h.nonneg j, le_rfl]
  · have a1 := h.bd c h.lab _ h1
    have a2 := h.bd c h.lab _ h2
    have := h.eq
    rw [eQ, eN] at this
    linarith

theorem Maxi.right (hm : m ≤ 31 / 100) (h : Maxi m c l) {i : ℤ} (hi : l i ≠ 0) :
    l (i + 1) ≠ 0 := by
  intro h0
  have H := h.cut h0
  set k : ℤ → ℝ := fun j => if j ≤ i then l j else 0 with hk
  have x0 : 0 < l i := lt_of_le_of_ne (h.nonneg i) (Ne.symm hi)
  have ki : k i = l i := by simp [hk]
  have k1 : k (i + 1) = 0 := by simp [hk]
  have k2 : k (i + 1 + 1) = 0 := by simp [hk]
  have key (σ t e : ℝ) (hσ : σ ∈ Set.Icc (-1 : ℝ) 1) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
      (c (i - 1) - 1 / 2) * (t - c i) * l i ^ 2 + s t * (l i * e) + d t σ * e ^ 2 ≤ m * e ^ 2 := by
    let c' : ℤ → ℝ := fun j => if j < i then c j else if j = i then t else σ
    let l' : ℤ → ℝ := fun j => if j = i + 1 then e else k j
    have hc' : Lab c' := fun j => by
      dsimp only [c']; split_ifs; exacts [h.lab j, ht, hσ]
    have hl' : ∀ j ∉ ({i, i + 1} : Finset ℤ), l' j = k j := fun j hj => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [l', hj.2]
    have := H.change hc' {i, i + 1} hl' fun j hj => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      rcases lt_or_gt_of_ne hj.1 with hj' | hj'
      · simp [q, c', l', hj', show j - 1 < i by omega, show j ≠ i + 1 by omega,
          show j ≠ i by omega]
      · simp [q, l', k, hj.2, show ¬ j ≤ i by omega]
    rw [Finset.sum_pair (by omega), Finset.sum_pair (by omega)] at this
    have a1 : c' (i - 1) = c (i - 1) := by simp [c']
    have a2 : c' i = t := by simp [c']
    have a3 : c' (i + 1) = σ := by simp [c']
    have b1 : l' i = l i := by simp [l', ki]
    have b2 : l' (i + 1) = e := by simp [l']
    have b3 : l' (i + 1 + 1) = 0 := by simp [l', k2]
    simp only [q, add_sub_cancel_right, a1, a2, a3, b1, b2, b3, ki, k1, k2] at this
    have e1 : d (c (i - 1)) t - d (c (i - 1)) (c i) = (c (i - 1) - 1 / 2) * (t - c i) := by
      unfold d; ring
    rw [← e1]
    nlinarith [this]
  have s1 : 99 / 500 ≤ s (49 / 50) := Real.le_sqrt_of_sq_le (by norm_num)
  have s2 : 99 / 500 ≤ s (-(49 / 50)) := by rw [s_neg]; exact s1
  have hu := h.lab (i - 1)
  have hw := h.lab i
  have x2 : 0 < l i ^ 2 := by positivity
  rcases le_or_gt (1 / 2) (c (i - 1)) with hc | hc
  · have := key 1 (49 / 50) (3 / 10 * l i) (by norm_num) (by norm_num)
    have h3 : -(1 / 100) ≤ (c (i - 1) - 1 / 2) * (49 / 50 - c i) := by nlinarith [hu.2, hw.2]
    have e : d (49 / 50) 1 = -(3 / 100) := by norm_num [d]
    rw [e] at this
    nlinarith [mul_le_mul_of_nonneg_right h3 x2.le, mul_le_mul_of_nonneg_right s1 x2.le,
      mul_le_mul_of_nonneg_right hm x2.le]
  · have := key (-1) (-(49 / 50)) (3 / 10 * l i) (by norm_num) (by norm_num)
    have h3 : -(3 / 100) ≤ (c (i - 1) - 1 / 2) * (-(49 / 50) - c i) := by nlinarith [hu.1, hw.1]
    have e : d (-(49 / 50)) (-1) = -(1 / 100) := by norm_num [d]
    rw [e] at this
    nlinarith [mul_le_mul_of_nonneg_right h3 x2.le, mul_le_mul_of_nonneg_right s2 x2.le,
      mul_le_mul_of_nonneg_right hm x2.le]

theorem Maxi.left (hm : m ≤ 31 / 100) (h : Maxi m c l) {i : ℤ} (hi : l i ≠ 0) :
    l (i - 1) ≠ 0 := by
  have := h.reflect.right hm (i := 1 - i) (by simpa using hi)
  simpa [show 1 - (1 - i + 1) = i - 1 by ring] using this

theorem Maxi.pos (hm : m ≤ 31 / 100) (h : Maxi m c l) (hN : 0 < N l) (i : ℤ) : 0 < l i := by
  refine lt_of_le_of_ne (h.nonneg i) (Ne.symm ?_)
  obtain ⟨j, hj⟩ : ∃ j, l j ≠ 0 := by
    by_contra hh; push_neg at hh
    simp [N, hh] at hN
  have r (n : ℕ) : l (j + n) ≠ 0 := by
    induction n with
    | zero => simpa using hj
    | succ n ih => have := h.right hm ih; push_cast; rwa [← add_assoc]
  have r' (n : ℕ) : l (j - n) ≠ 0 := by
    induction n with
    | zero => simpa using hj
    | succ n ih => have := h.left hm ih; push_cast; rwa [← sub_sub]
  rcases le_total j i with hij | hij
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hij)
    have := r n; rwa [← hn, add_sub_cancel] at this
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hij)
    have := r' n; rwa [← hn, sub_sub_cancel] at this

/-- The optimal label between two positive weights. -/
theorem Maxi.label (h : Maxi m c l) (hl : ∀ i, 0 < l i) (i : ℤ) :
    c i * (l i * l (i + 1)) =
      s (c i) * ((c (i - 1) - 1 / 2) * l i ^ 2 + (c (i + 1) + 1 / 2) * l (i + 1) ^ 2) := by
  set A := (c (i - 1) - 1 / 2) * l i ^ 2 + (c (i + 1) + 1 / 2) * l (i + 1) ^ 2 with hA
  set B := l i * l (i + 1) with hB
  have B0 : 0 < B := mul_pos (hl _) (hl _)
  have key (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) : t * A + s t * B ≤ c i * A + s (c i) * B := by
    let c' : ℤ → ℝ := fun j => if j = i then t else c j
    have := h.change (c' := c') (l' := l)
      (fun j => by dsimp only [c']; split_ifs; exacts [ht, h.lab j]) {i, i + 1}
      (fun _ _ => rfl) fun j hj => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        simp [q, c', hj.1, show j - 1 ≠ i by omega]
    simp only [sub_self, Finset.sum_const_zero, mul_zero] at this
    rw [Finset.sum_pair (by omega)] at this
    simp [q, c'] at this
    unfold d at this
    rw [hA, hB]
    linarith
  set ρ := √(A ^ 2 + B ^ 2)
  have hρ : ρ ^ 2 = A ^ 2 + B ^ 2 := Real.sq_sqrt (by positivity)
  have ρ0 : 0 < ρ := Real.sqrt_pos.2 (by positivity)
  have ht : A / ρ ∈ Set.Icc (-1 : ℝ) 1 := by
    have := abs_le_of_sq_le_sq' (show A ^ 2 ≤ ρ ^ 2 by rw [hρ]; nlinarith [sq_nonneg B]) ρ0.le
    exact ⟨by rw [le_div_iff₀ ρ0]; linarith [this.1], by rw [div_le_one ρ0]; exact this.2⟩
  have hst : s (A / ρ) = B / ρ := by
    rw [s, show 1 - (A / ρ) ^ 2 = (B / ρ) ^ 2 by field_simp; rw [hρ]; ring]
    exact Real.sqrt_sq (by positivity)
  have h1 := key _ ht
  rw [hst, show A / ρ * A + B / ρ * B = ρ by field_simp; rw [hρ]] at h1
  have h2 : ρ ^ 2 ≤ (c i * A + s (c i) * B) ^ 2 := pow_le_pow_left₀ ρ0.le h1 2
  have h3 := s_sq (h.lab i)
  have h4 : (c i * B - s (c i) * A) ^ 2 ≤ 0 := by
    have : (c i * B - s (c i) * A) ^ 2 =
        (A ^ 2 + B ^ 2) * (c i ^ 2 + s (c i) ^ 2) - (c i * A + s (c i) * B) ^ 2 := by ring
    rw [this, h3, ← hρ]; linarith
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h4 (sq_nonneg _)))

theorem Maxi.s_pos (h : Maxi m c l) (hl : ∀ i, 0 < l i) (i : ℤ) : 0 < s (c i) := by
  refine lt_of_le_of_ne (s_nonneg _) fun h0 => ?_
  have h1 := h.label hl i
  have h2 := s_sq (h.lab i)
  rw [← h0, zero_mul] at h1
  have : c i = 0 := (mul_eq_zero.1 h1).resolve_right (mul_pos (hl _) (hl _)).ne'
  rw [← h0, this] at h2; norm_num at h2

/-- No maximiser among all chains has decreasing labels in a finite set. -/
theorem Maxi.infinite (hm : 1 / 4 < m) (hm' : m ≤ 31 / 100) (h : Maxi m c l) (hN : 0 < N l)
    (ha : Antitone c) : (Set.range c).Infinite := by
  intro hf
  have hl := h.pos hm' hN
  have hD := defect_eq_zero h.lab h.sq (fun c' hc' => by
    rw [Set.mem_singleton_iff] at hc'; subst hc'; exact h.bd _ h.lab) h.eq
  obtain ⟨_, ⟨i₀, rfl⟩, hmax⟩ := hf.exists_maximalFor id _ (Set.range_nonempty c)
  have hc0 (j : ℤ) (hj : j ≤ i₀) : c j = c i₀ :=
    le_antisymm (hmax ⟨j, rfl⟩ (ha hj)) (ha hj)
  set a := c i₀ with haa
  have hs : 0 < s a := h.s_pos hl i₀
  -- the recurrence where the labels are constant
  have rc (j : ℤ) (h1 : c (j - 1) = a) (h2 : c j = a) :
      (m - d a a) * l j = s a / 2 * (l (j - 1) + l (j + 1)) := by
    have := hD j; rw [defect, h1, h2] at this; linarith
  -- the discrete Wronskian is constant, and tends to zero
  have W (n : ℕ) : l (i₀ - n + 1) * l (i₀ - n - 1) - l (i₀ - n) ^ 2 =
      l (i₀ + 1) * l (i₀ - 1) - l i₀ ^ 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← ih]; push_cast
      have r1 := rc (i₀ - n) (hc0 _ (by omega)) (hc0 _ (by omega))
      have r2 := rc (i₀ - n - 1) (hc0 _ (by omega)) (hc0 _ (by omega))
      rw [sub_add_cancel] at r2
      rw [show i₀ - ((n : ℤ) + 1) = i₀ - n - 1 by ring, sub_add_cancel]
      refine mul_left_cancel₀ (show s a / 2 ≠ 0 by positivity) ?_
      linear_combination l (i₀ - ↑n - 1) * r1 - l (i₀ - ↑n) * r2
  have L (k : ℤ) : Tendsto (fun n : ℕ => l (i₀ - n + k)) atTop (𝓝 0) := by
    have h1 := h.sq.tendsto_cofinite_zero
    have h2 : Function.Injective (fun n : ℕ => i₀ - (n : ℤ) + k) := fun x y hxy => by
      simp only at hxy; omega
    have h3 := (h1.comp h2.tendsto_cofinite).sqrt
    rw [Nat.cofinite_eq_atTop, Real.sqrt_zero] at h3
    exact h3.congr fun n => Real.sqrt_sq (hl _).le
  have W0 : l (i₀ + 1) * l (i₀ - 1) - l i₀ ^ 2 = 0 := by
    have := ((L 1).mul (L (-1))).sub ((L 0).pow 2)
    norm_num at this
    refine tendsto_nhds_unique (tendsto_const_nhds.congr fun n => ?_) this
    rw [← W n]; simp [sub_eq_add_neg]
  -- propagation to the right
  have P (n : ℕ) : (∀ j ≤ i₀ + n, c j = a) ∧
      l (i₀ + n + 1) * l (i₀ + n - 1) = l (i₀ + n) ^ 2 := by
    induction n with
    | zero => exact ⟨by simpa using hc0, by simpa using sub_eq_zero.1 W0⟩
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih
      push_cast
      set i := i₀ + (n : ℤ)
      rw [← add_assoc, add_sub_cancel_right]
      have x0 := hl (i - 1)
      have y0 := hl i
      have z0 := hl (i + 1)
      have k1 := h.label hl (i - 1)
      have k2 := h.label hl i
      rw [sub_add_cancel, h1 (i - 1) (by omega), h1 (i - 1 - 1) (by omega), h1 i le_rfl] at k1
      rw [h1 i le_rfl, h1 (i - 1) (by omega)] at k2
      have hb : c (i + 1) = a := by
        have : s a * l (i - 1) ^ 2 * l (i + 1) ^ 2 * (c (i + 1) - a) = 0 := by
          linear_combination -(l (i - 1) ^ 2) * k2 + (l i ^ 2) * k1 +
            (a * l (i - 1) * l i - s a * (a + 1 / 2) * (l (i + 1) * l (i - 1) + l i ^ 2)) * h2
        have hne : s a * l (i - 1) ^ 2 * l (i + 1) ^ 2 ≠ 0 := by positivity
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hne)
      refine ⟨fun j hj => ?_, ?_⟩
      · rcases eq_or_lt_of_le hj with rfl | hj
        · exact hb
        · exact h1 j (by omega)
      · have r1 := rc i (h1 _ (by omega)) (h1 _ le_rfl)
        have r2 := rc (i + 1) (by simpa using h1 _ le_rfl) hb
        rw [add_sub_cancel_right] at r2
        refine mul_left_cancel₀ (show s a / 2 ≠ 0 by positivity) ?_
        linear_combination l (i + 1) * r1 - l i * r2 + s a / 2 * h2
  have hconst (j : ℤ) : c j = a := (P (j - i₀).toNat).1 j (by omega)
  have := Q_le_of_monotone h.lab h.sq (fun x y _ => by rw [hconst x, hconst y])
  rw [h.eq] at this
  nlinarith

end

end MIPStar.I3322
