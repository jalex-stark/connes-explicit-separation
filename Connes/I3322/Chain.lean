import Mathlib

/-!
# Chains of labels and their quadratic form

A chain is a sequence of labels `c i ∈ [-1,1]` and weights `l i`, `i : ℤ`. Its form is
`∑ d(c_{i-1}, c_i) l_i² + ∑ s(c_i) l_i l_{i+1}`. These are the Pál–Vértesi strategies for
the `I₃₃₂₂` inequality, written on the line (arXiv:1006.3032).
-/

namespace MIPStar.I3322

open Filter Topology

noncomputable section

/-- The coupling between neighbouring weights. -/
def s (c : ℝ) : ℝ := √(1 - c ^ 2)

/-- The diagonal coefficient of the weight between the labels `a` and `b`. -/
def d (a b : ℝ) : ℝ := a * b + (a - b) / 2 - 1

/-- Labels lie in `[-1,1]`. -/
def Lab (c : ℤ → ℝ) : Prop := ∀ i, c i ∈ Set.Icc (-1 : ℝ) 1

/-- Square-summable weights. -/
def Sq (l : ℤ → ℝ) : Prop := Summable fun i => l i ^ 2

/-- The squared norm of the weights. -/
def N (l : ℤ → ℝ) : ℝ := ∑' i, l i ^ 2

/-- One term of the chain form. -/
def q (c l : ℤ → ℝ) (i : ℤ) : ℝ := d (c (i - 1)) (c i) * l i ^ 2 + s (c i) * (l i * l (i + 1))

/-- The chain form. -/
def Q (c l : ℤ → ℝ) : ℝ := ∑' i, q c l i

theorem s_nonneg (c : ℝ) : 0 ≤ s c := Real.sqrt_nonneg _

theorem s_sq {c : ℝ} (h : c ∈ Set.Icc (-1 : ℝ) 1) : s c ^ 2 = 1 - c ^ 2 :=
  Real.sq_sqrt (by nlinarith [h.1, h.2])

theorem s_le_one (c : ℝ) : s c ≤ 1 :=
  Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg c])

theorem s_neg (c : ℝ) : s (-c) = s c := by simp [s]

theorem continuous_s : Continuous s := by unfold s; fun_prop

theorem d_neg (a b : ℝ) : d (-b) (-a) = d a b := by unfold d; ring

theorem d_nonpos {a b : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1) (hb : b ∈ Set.Icc (-1 : ℝ) 1) :
    d a b ≤ 0 := by
  unfold d
  nlinarith [mul_nonneg (sub_nonneg.2 ha.2) (neg_le_iff_add_nonneg.1 hb.1),
    mul_nonneg (sub_nonneg.2 hb.2) (neg_le_iff_add_nonneg.1 ha.1), ha.1, ha.2, hb.1, hb.2]

theorem d_ge {a b : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1) (hb : b ∈ Set.Icc (-1 : ℝ) 1) :
    -3 ≤ d a b := by
  unfold d
  nlinarith [mul_nonneg (sub_nonneg.2 ha.2) (sub_nonneg.2 hb.2),
    mul_nonneg (neg_le_iff_add_nonneg.1 hb.1) (neg_le_iff_add_nonneg.1 ha.1),
    ha.1, ha.2, hb.1, hb.2]

/-- The row-sum bound. The exact maximum of the left side is `(√5 - 1)/4`. -/
theorem row {a b : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1) (hb : b ∈ Set.Icc (-1 : ℝ) 1) :
    d a b + s a / 2 + s b / 2 ≤ 31 / 100 := by
  obtain ⟨A, hA, rfl⟩ : ∃ A ∈ Set.Icc 0 Real.pi, Real.cos A = a :=
    ⟨Real.arccos a, ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, Real.cos_arccos ha.1 ha.2⟩
  obtain ⟨B, hB, rfl⟩ : ∃ B ∈ Set.Icc 0 Real.pi, Real.cos B = b :=
    ⟨Real.arccos b, ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, Real.cos_arccos hb.1 hb.2⟩
  have hs {x : ℝ} (hx : x ∈ Set.Icc 0 Real.pi) : s (Real.cos x) = Real.sin x := by
    rw [s, ← Real.abs_sin_eq_sqrt_one_sub_cos_sq, abs_of_nonneg (Real.sin_nonneg_of_mem_Icc hx)]
  rw [hs hA, hs hB, d]
  obtain ⟨m, v, rfl, rfl⟩ : ∃ m v, A = m + v ∧ B = m - v := ⟨(A + B) / 2, (A - B) / 2, by ring, by ring⟩
  rw [Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]
  have h1 := Real.sin_sq_add_cos_sq m
  have h2 := Real.sin_sq_add_cos_sq v
  set x := Real.sin m
  set y := Real.cos m
  set p := Real.sin v
  set r := Real.cos v
  have e : (y * r - x * p) * (y * r + x * p) = 1 - x ^ 2 - p ^ 2 := by
    have : y ^ 2 = 1 - x ^ 2 := by linarith
    have : r ^ 2 = 1 - p ^ 2 := by linarith
    calc _ = y ^ 2 * r ^ 2 - x ^ 2 * p ^ 2 := by ring
      _ = _ := by rw [‹y ^ 2 = _›, ‹r ^ 2 = _›]; ring
  rw [e]
  nlinarith [sq_nonneg (x - (r - p) / 2), sq_nonneg (r + 25 / 6 * p), sq_nonneg p, sq_nonneg r]

/-- The diagonal coefficient splits into two equal parts and a term that telescopes. -/
theorem d_eq {a b : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1) (hb : b ∈ Set.Icc (-1 : ℝ) 1) :
    d a b = -s a ^ 2 / 2 - s b ^ 2 / 2 + (a - b) / 2 - (a - b) ^ 2 / 2 := by
  rw [s_sq ha, s_sq hb, d]; ring

/-! ### Summability -/

theorem Sq.shift {l : ℤ → ℝ} (h : Sq l) (k : ℤ) : Sq fun i => l (i + k) :=
  (Equiv.addRight k).summable_iff.mpr h

theorem N_shift (l : ℤ → ℝ) (k : ℤ) : (∑' i, l (i + k) ^ 2) = N l :=
  (Equiv.addRight k).tsum_eq fun i => l i ^ 2

theorem Sq.mul_bdd {l : ℤ → ℝ} (h : Sq l) {f : ℤ → ℝ} {C : ℝ} (hf : ∀ i, |f i| ≤ C) :
    Summable fun i => f i * l i ^ 2 :=
  Summable.of_norm_bounded (h.mul_left C) fun i => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (l i))]
    exact mul_le_mul_of_nonneg_right (hf i) (sq_nonneg _)

theorem q_abs_le {c : ℤ → ℝ} (hc : Lab c) (l : ℤ → ℝ) (i : ℤ) :
    |q c l i| ≤ 4 * l i ^ 2 + l (i + 1) ^ 2 := by
  have h1 := d_nonpos (hc (i - 1)) (hc i)
  have h2 := d_ge (hc (i - 1)) (hc i)
  have h3 := s_nonneg (c i)
  have h4 := s_le_one (c i)
  have h5 : |l i * l (i + 1)| ≤ (l i ^ 2 + l (i + 1) ^ 2) / 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (l i + l (i+1)), sq_nonneg (l i - l (i+1))]
  calc |q c l i| ≤ |d (c (i - 1)) (c i) * l i ^ 2| + |s (c i) * (l i * l (i + 1))| := abs_add_le _ _
    _ ≤ 3 * l i ^ 2 + 1 * ((l i ^ 2 + l (i + 1) ^ 2) / 2) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (l i)), abs_of_nonneg h3]
      gcongr
      · rw [abs_le]; constructor <;> linarith
    _ ≤ _ := by nlinarith [sq_nonneg (l i), sq_nonneg (l (i + 1))]

theorem summable_q {c l : ℤ → ℝ} (hc : Lab c) (hl : Sq l) : Summable (q c l) :=
  Summable.of_norm_bounded ((hl.mul_left 4).add (hl.shift 1)) (q_abs_le hc l)

theorem N_nonneg (l : ℤ → ℝ) : 0 ≤ N l := tsum_nonneg fun _ => sq_nonneg _

theorem le_N {l : ℤ → ℝ} (h : Sq l) (i : ℤ) : l i ^ 2 ≤ N l :=
  h.le_tsum i fun _ _ => sq_nonneg _

theorem N_pos {l : ℤ → ℝ} (h : Sq l) {i : ℤ} (hi : l i ≠ 0) : 0 < N l :=
  lt_of_lt_of_le (by positivity) (le_N h i)

/-! ### Upper bounds on the form -/

/-- Moving half of each coupling to the next site. -/
theorem Q_le_rows {c l : ℤ → ℝ} (hc : Lab c) (hl : Sq l) {f : ℤ → ℝ} {C : ℝ} (hf : ∀ i, |f i| ≤ C)
    (h : ∀ i, d (c (i - 1)) (c i) + s (c (i - 1)) / 2 + s (c i) / 2 ≤ f i) :
    Q c l ≤ ∑' i, f i * l i ^ 2 := by
  have b (i : ℤ) : |s (c i) / 2| ≤ 1 := by
    rw [abs_of_nonneg (by have := s_nonneg (c i); positivity)]
    linarith [s_le_one (c i)]
  have b' (i : ℤ) : |s (c (i - 1)) / 2| ≤ 1 := b (i - 1)
  have bd (i : ℤ) : |d (c (i - 1)) (c i)| ≤ 3 := by
    rw [abs_le]; exact ⟨d_ge (hc _) (hc _), by linarith [d_nonpos (hc (i - 1)) (hc i)]⟩
  have S0 := hl.mul_bdd bd
  have S1 := hl.mul_bdd b
  have S2 := hl.mul_bdd b'
  have e : (∑' i, s (c i) / 2 * l (i + 1) ^ 2) = ∑' i, s (c (i - 1)) / 2 * l i ^ 2 := by
    rw [← (Equiv.addRight (1 : ℤ)).tsum_eq fun i => s (c (i - 1)) / 2 * l i ^ 2]
    simp
  have S3 : Summable fun i => s (c i) / 2 * l (i + 1) ^ 2 := by
    refine ((Equiv.addRight (1 : ℤ)).summable_iff.mpr S2).congr fun i => ?_
    simp
  calc Q c l ≤ ∑' i, ((d (c (i - 1)) (c i) * l i ^ 2 + s (c i) / 2 * l i ^ 2)
          + s (c i) / 2 * l (i + 1) ^ 2) := by
        refine (summable_q hc hl).tsum_le_tsum (fun i => ?_) ((S0.add S1).add S3)
        unfold q
        nlinarith [mul_nonneg (s_nonneg (c i)) (sq_nonneg (l i - l (i + 1)))]
    _ = ∑' i, ((d (c (i - 1)) (c i) * l i ^ 2 + s (c i) / 2 * l i ^ 2)
          + s (c (i - 1)) / 2 * l i ^ 2) := by
        rw [(S0.add S1).tsum_add S3, e, ← (S0.add S1).tsum_add S2]
    _ ≤ _ := by
        refine ((S0.add S1).add S2).tsum_le_tsum (fun i => ?_) (hl.mul_bdd hf)
        nlinarith [mul_nonneg (sub_nonneg.2 (h i)) (sq_nonneg (l i))]

theorem Q_le {c l : ℤ → ℝ} (hc : Lab c) (hl : Sq l) : Q c l ≤ 31 / 100 * N l := by
  have := Q_le_rows hc hl (f := fun _ => 31 / 100) (C := 1) (fun _ => by norm_num [abs_le])
    fun i => row (hc _) (hc _)
  rwa [tsum_mul_left] at this

theorem row_quarter {a b : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1) (hb : b ∈ Set.Icc (-1 : ℝ) 1) :
    d a b + s a / 2 + s b / 2 ≤ 1 / 4 + (a - b) / 2 := by
  rw [d_eq ha hb]
  nlinarith [sq_nonneg (s a - 1 / 2), sq_nonneg (s b - 1 / 2), sq_nonneg (a - b)]

/-- Increasing labels cannot beat `1/4`. -/
theorem Q_le_of_monotone {c l : ℤ → ℝ} (hc : Lab c) (hl : Sq l) (hm : Monotone c) :
    Q c l ≤ 1 / 4 * N l := by
  have := Q_le_rows hc hl (f := fun _ => 1 / 4) (C := 1) (fun _ => by norm_num [abs_le])
    fun i => (row_quarter (hc _) (hc _)).trans (by linarith [hm (show i - 1 ≤ i by omega)])
  rwa [tsum_mul_left] at this

theorem sum_steps {c : ℤ → ℝ} (hc : Lab c) (ha : Antitone c) (t : Finset ℤ) :
    ∑ i ∈ t, (c (i - 1) - c i) ≤ 2 := by
  have key (a : ℤ) (n : ℕ) : ∑ i ∈ Finset.Ico a (a + n), (c (i - 1) - c i) = c (a - 1) - c (a + n - 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have : Finset.Ico a (a + ((n + 1 : ℕ) : ℤ)) = insert (a + n) (Finset.Ico a (a + n)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; push_cast; omega
      rw [this, Finset.sum_insert (by simp), ih]
      push_cast
      rw [show a + ((n : ℤ) + 1) - 1 = a + n by ring]
      ring
  obtain ⟨a, n, h⟩ : ∃ (a : ℤ) (n : ℕ), t ⊆ Finset.Ico a (a + n) := by
    rcases t.eq_empty_or_nonempty with rfl | ht
    · exact ⟨0, 0, by simp⟩
    · refine ⟨t.min' ht, (t.max' ht + 1 - t.min' ht).toNat, fun x hx => ?_⟩
      have h1 := t.min'_le x hx
      have h2 := t.le_max' x hx
      rw [Finset.mem_Ico]; omega
  calc _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg h
        fun i _ _ => sub_nonneg.2 (ha (show i - 1 ≤ i by omega))
    _ ≤ 2 := by rw [key]; linarith [(hc (a - 1)).2, (hc (a + n - 1)).1]

/-- Coladangelo's localisation estimate (arXiv:2609.06038) for decreasing labels: a value above
`1/4` keeps some weight large. -/
theorem Q_le_of_antitone {c l : ℤ → ℝ} (hc : Lab c) (hl : Sq l) (ha : Antitone c) {M : ℝ}
    (hM : ∀ i, l i ^ 2 ≤ M) : Q c l ≤ 1 / 4 * N l + M := by
  have hd (i : ℤ) : 0 ≤ c (i - 1) - c i := sub_nonneg.2 (ha (show i - 1 ≤ i by omega))
  have bd (i : ℤ) : |(c (i - 1) - c i) / 2| ≤ 1 := by
    rw [abs_of_nonneg (by linarith [hd i])]; linarith [(hc (i - 1)).2, (hc i).1]
  have b1 : ∀ i : ℤ, |(1 / 4 : ℝ)| ≤ 1 := fun _ => by norm_num [abs_le]
  have := Q_le_rows hc hl (f := fun i => 1 / 4 + (c (i - 1) - c i) / 2) (C := 2)
    (fun i => (abs_add_le _ _).trans (by linarith [bd i, b1 i])) fun i => row_quarter (hc _) (hc _)
  refine this.trans ?_
  simp only [add_mul]
  rw [(hl.mul_bdd b1).tsum_add (hl.mul_bdd bd), tsum_mul_left]
  refine add_le_add le_rfl ?_
  have hM0 : 0 ≤ M := (sq_nonneg _).trans (hM 0)
  refine Real.tsum_le_of_sum_le (fun i => mul_nonneg (by linarith [hd i]) (sq_nonneg _)) fun t => ?_
  calc _ ≤ ∑ i ∈ t, (c (i - 1) - c i) * (M / 2) :=
        Finset.sum_le_sum fun i _ => by nlinarith [mul_le_mul_of_nonneg_left (hM i) (hd i)]
    _ ≤ _ := by rw [← Finset.sum_mul]; nlinarith [sum_steps hc ha t]

/-! ### Symmetries and absolute values -/

theorem Q_abs {c l : ℤ → ℝ} (hc : Lab c) (hl : Sq l) : Q c l ≤ Q c fun i => |l i| := by
  refine (summable_q hc hl).tsum_le_tsum (fun i => ?_)
    (summable_q hc (show Summable _ by simpa [sq_abs] using hl))
  unfold q
  rw [sq_abs, ← abs_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_abs_self _) (s_nonneg _))

theorem Q_shift (c l : ℤ → ℝ) (k : ℤ) : Q (fun i => c (i + k)) (fun i => l (i + k)) = Q c l := by
  unfold Q
  rw [← (Equiv.addRight k).tsum_eq (q c l)]
  refine tsum_congr fun i => ?_
  simp only [q, Equiv.coe_addRight]
  rw [show i - 1 + k = i + k - 1 by ring, show i + 1 + k = i + k + 1 by ring]

/-- Reflecting the line and changing the sign of the labels. -/
theorem Q_reflect {c l : ℤ → ℝ} (hc : Lab c) (hl : Sq l) :
    Q (fun i => -c (-i)) (fun i => l (1 - i)) = Q c l := by
  have bd (i : ℤ) : |d (c (i - 1)) (c i)| ≤ 3 := by
    rw [abs_le]; exact ⟨d_ge (hc _) (hc _), by linarith [d_nonpos (hc (i - 1)) (hc i)]⟩
  have S0 := hl.mul_bdd bd
  have S1 : Summable fun i => s (c i) * (l i * l (i + 1)) :=
    ((summable_q hc hl).sub S0).congr fun i => by simp [q]
  have e0 := (Equiv.subLeft (1 : ℤ)).tsum_eq fun i => d (c (i - 1)) (c i) * l i ^ 2
  have e1 := (Equiv.neg ℤ).tsum_eq fun i => s (c i) * (l i * l (i + 1))
  have T0 := (Equiv.subLeft (1 : ℤ)).summable_iff.mpr S0
  have T1 := (Equiv.neg ℤ).summable_iff.mpr S1
  unfold Q
  rw [show (∑' i, q c l i) = _ from S0.tsum_add S1, ← e0, ← e1]
  refine Eq.trans (tsum_congr fun i => ?_) (T0.tsum_add T1)
  simp only [q, Function.comp_apply, Equiv.subLeft_apply, Equiv.neg_apply, d_neg, s_neg]
  rw [show -(i - 1) = 1 - i by ring, show 1 - i - 1 = -i by ring, show 1 - (i + 1) = -i by ring,
    show -i + 1 = 1 - i by ring]
  ring

theorem Lab.reflect {c : ℤ → ℝ} (hc : Lab c) : Lab fun i => -c (-i) := fun i =>
  ⟨by linarith [(hc (-i)).2], by linarith [(hc (-i)).1]⟩

theorem Sq.reflect {l : ℤ → ℝ} (hl : Sq l) : Sq fun i => l (1 - i) :=
  ((Equiv.subLeft (1 : ℤ)).summable_iff (f := fun i => l i ^ 2)).mpr hl

theorem N_reflect (l : ℤ → ℝ) : N (fun i => l (1 - i)) = N l := by
  unfold N
  exact (Equiv.subLeft (1 : ℤ)).tsum_eq fun i => l i ^ 2

theorem Q_smul (c l : ℤ → ℝ) (r : ℝ) : Q c (fun i => r * l i) = r ^ 2 * Q c l := by
  unfold Q; rw [← tsum_mul_left]; exact tsum_congr fun i => by unfold q; ring

theorem N_smul (l : ℤ → ℝ) (r : ℝ) : N (fun i => r * l i) = r ^ 2 * N l := by
  unfold N; rw [← tsum_mul_left]; exact tsum_congr fun i => by ring

end

end MIPStar.I3322
