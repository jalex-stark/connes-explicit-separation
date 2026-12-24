import Connes.I3322.Compact

/-!
# From tables of label probabilities to monotone chains

A table `θ` is a probability distribution on pairs of labels. Its functional `Phi` bounds the
value of a strategy (`Upper.lean`). For fixed marginals `Phi` is largest when `θ` is a monotone
coupling, and then the expansion of `θ` into chains (Pauwels, arXiv:2608.29734) uses
monotone chains only.
Using the monotone coupling for every table is due to Connor (*Maximal I₃₃₂₂ Violation
Requires Infinite Local Dimension*, 2026).
-/

namespace MIPStar.I3322

open Filter Topology Finset

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Row marginal. -/
def rowm (θ : ι → ι → ℝ) (a : ι) : ℝ := ∑ b, θ a b

/-- Column marginal. -/
def colm (θ : ι → ι → ℝ) (b : ι) : ℝ := ∑ a, θ a b

/-- The functional of a table. -/
def Phi (x : ι → ℝ) (θ : ι → ι → ℝ) : ℝ :=
  ∑ a, ∑ b, d (x a) (x b) * θ a b + ∑ c, s (x c) * √(rowm θ c * colm θ c)

/-! ### Sums over paths -/

/-- Continue the path `γ` after time `n` with the constant `y`. -/
def ext (γ : ℕ → ι) (n : ℕ) (y : ι) : ℕ → ι := fun j => if j ≤ n then γ j else y

omit [Fintype ι] in
theorem ext_le (γ : ℕ → ι) {n j : ℕ} (y : ι) (h : j ≤ n) : ext γ n y j = γ j := by simp [ext, h]

omit [Fintype ι] in
theorem ext_succ (γ : ℕ → ι) (n : ℕ) (y : ι) : ext γ n y (n + 1) = y := by simp [ext]

/-- Sum over all paths `γ 0, …, γ n`. -/
def psum : ℕ → ((ℕ → ι) → ℝ) → ℝ
  | 0, F => ∑ a, F fun _ => a
  | n + 1, F => psum n fun γ => ∑ y, F (ext γ n y)

theorem psum_mono {n : ℕ} {F G : (ℕ → ι) → ℝ} (h : ∀ γ, F γ ≤ G γ) : psum n F ≤ psum n G := by
  induction n generalizing F G with
  | zero => exact sum_le_sum fun _ _ => h _
  | succ n ih => exact ih fun γ => sum_le_sum fun _ _ => h _

theorem psum_add (n : ℕ) (F G : (ℕ → ι) → ℝ) :
    psum n (fun γ => F γ + G γ) = psum n F + psum n G := by
  induction n generalizing F G with
  | zero => exact sum_add_distrib
  | succ n ih => simp only [psum, sum_add_distrib, ih]

theorem psum_mul (n : ℕ) (r : ℝ) (F : (ℕ → ι) → ℝ) :
    psum n (fun γ => r * F γ) = r * psum n F := by
  induction n generalizing F with
  | zero => exact (mul_sum _ _ _).symm
  | succ n ih => simp only [psum, ← mul_sum, ih]

theorem psum_sum {κ : Type*} (n : ℕ) (t : Finset κ) (F : κ → (ℕ → ι) → ℝ) :
    psum n (fun γ => ∑ k ∈ t, F k γ) = ∑ k ∈ t, psum n (F k) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using psum_mul n 0 fun _ : ℕ → ι => (0 : ℝ)
  | insert k t hk ih => simp only [sum_insert hk, psum_add, ih]

/-! ### The weights of the paths -/

section Weights

variable (θ : ι → ι → ℝ)

/-- The Markov weight of the path `γ 0, …, γ n`. -/
def pp (n : ℕ) (γ : ℕ → ι) : ℝ :=
  rowm θ (γ 0) * ∏ j ∈ range n, θ (γ j) (γ (j + 1)) / rowm θ (γ j)

/-- The factor that turns the weight at time `0` into the weight at time `n`. -/
def kk (n : ℕ) (γ : ℕ → ι) : ℝ := ∏ j ∈ range n, rowm θ (γ (j + 1)) / colm θ (γ (j + 1))

theorem pp_ext (n : ℕ) (γ : ℕ → ι) (y : ι) :
    pp θ (n + 1) (ext γ n y) = pp θ n γ * (θ (γ n) y / rowm θ (γ n)) := by
  unfold pp
  rw [prod_range_succ, ext_succ, ext_le γ y le_rfl, ext_le γ y (Nat.zero_le n), mul_assoc]
  congr 2
  refine prod_congr rfl fun j hj => ?_
  have := mem_range.1 hj
  rw [ext_le γ y (by omega), ext_le γ y (by omega)]

theorem kk_ext {n i : ℕ} (h : i ≤ n) (γ : ℕ → ι) (y : ι) : kk θ i (ext γ n y) = kk θ i γ := by
  unfold kk
  refine prod_congr rfl fun j hj => ?_
  have := mem_range.1 hj
  rw [ext_le γ y (by omega)]

theorem kk_succ (n : ℕ) (γ : ℕ → ι) :
    kk θ (n + 1) γ = kk θ n γ * (rowm θ (γ (n + 1)) / colm θ (γ (n + 1))) := prod_range_succ _ _

variable {θ}

theorem psum_last (hR : ∀ a, 0 < rowm θ a) (hC : ∀ a, 0 < colm θ a) (n : ℕ) (h : ι → ℝ) :
    psum n (fun γ => pp θ n γ * kk θ n γ * h (γ n)) = ∑ c, rowm θ c * h c := by
  induction n generalizing h with
  | zero => simp [psum, pp, kk]
  | succ n ih =>
    have e (γ : ℕ → ι) : ∑ y, pp θ (n + 1) (ext γ n y) * kk θ (n + 1) (ext γ n y) *
        h (ext γ n y (n + 1)) = pp θ n γ * kk θ n γ *
          ∑ y, θ (γ n) y / rowm θ (γ n) * (rowm θ y / colm θ y) * h y := by
      rw [mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [pp_ext, kk_succ, kk_ext θ le_rfl, ext_succ]; ring
    simp only [psum, e]
    rw [ih fun c => ∑ y, θ c y / rowm θ c * (rowm θ y / colm θ y) * h y]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    have h1 (c : ι) : rowm θ c * (θ c y / rowm θ c * (rowm θ y / colm θ y) * h y) =
        θ c y * (rowm θ y / colm θ y * h y) := by
      have := (hR c).ne'; field_simp
    simp only [h1, ← sum_mul]
    change colm θ y * _ = _
    have := (hC y).ne'; field_simp

theorem psum_pair (hR : ∀ a, 0 < rowm θ a) (hC : ∀ a, 0 < colm θ a) {n i : ℕ} (hi : i < n)
    (g : ι → ι → ℝ) :
    psum n (fun γ => pp θ n γ * kk θ i γ * g (γ i) (γ (i + 1))) = ∑ a, ∑ b, θ a b * g a b := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · rw [← ih hi]
      simp only [psum]
      congr 1; funext γ
      have e (y : ι) : pp θ (n + 1) (ext γ n y) * kk θ i (ext γ n y) *
          g (ext γ n y i) (ext γ n y (i + 1)) =
          pp θ n γ * kk θ i γ * g (γ i) (γ (i + 1)) / rowm θ (γ n) * θ (γ n) y := by
        rw [pp_ext, kk_ext θ hi.le, ext_le γ y hi.le, ext_le γ y hi]; ring
      simp only [e, ← mul_sum]
      exact div_mul_cancel₀ _ (hR _).ne'
    · have e (γ : ℕ → ι) : ∑ y, pp θ (i + 1) (ext γ i y) * kk θ i (ext γ i y) *
          g (ext γ i y i) (ext γ i y (i + 1)) = pp θ i γ * kk θ i γ *
            ∑ y, θ (γ i) y / rowm θ (γ i) * g (γ i) y := by
        rw [mul_sum]
        refine sum_congr rfl fun y _ => ?_
        rw [pp_ext, kk_ext θ le_rfl, ext_le γ y le_rfl, ext_succ]; ring
      simp only [psum, e]
      rw [psum_last hR hC i fun c => ∑ y, θ c y / rowm θ c * g c y]
      refine sum_congr rfl fun c _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun y _ => ?_
      have := (hR c).ne'; field_simp

end Weights

/-! ### Finite chains -/

/-- A bound for chains on the line gives the bound for a finite monotone or antitone chain. -/
theorem finite_chain {X : Set ℝ} (hX : X ⊆ Set.Icc (-1) 1) {m : ℝ} (hm : 1 / 4 ≤ m)
    (hB : Bd (Cls X) m) {n : ℕ} {c l : ℕ → ℝ} (hc : ∀ i, c i ∈ X) (hl : l n = 0)
    (h : (∀ j < n, c j ≤ c (j + 1)) ∨ ∀ j < n, c (j + 1) ≤ c j) :
    ∑ i ∈ range n, (d (c i) (c (i + 1)) * l i ^ 2 + s (c (i + 1)) * (l i * l (i + 1))) ≤
      m * ∑ i ∈ range n, l i ^ 2 := by
  let c' : ℤ → ℝ := fun i => c (min i.toNat n)
  let l' : ℤ → ℝ := fun i => if 1 ≤ i ∧ i ≤ n then l (i - 1).toNat else 0
  let e : ℕ ↪ ℤ := ⟨fun i => (i : ℤ) + 1, fun a b h => by simpa using h⟩
  have hout (i : ℤ) (hi : i ∉ (range n).map e) : l' i = 0 := by
    refine if_neg fun h => hi ?_
    rw [Finset.mem_map]
    exact ⟨(i - 1).toNat, mem_range.2 (by omega), by simp [e]; omega⟩
  have hin (i : ℕ) (hi : i < n) : l' (i + 1) = l i := by
    simp only [l']; rw [if_pos (by omega)]; simp
  have hin' (i : ℕ) (hi : i < n) : l' (i + 1 + 1) = l (i + 1) := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi) with h1 | h1
    · have : i + 1 = n := h1
      rw [this, hl]; exact if_neg (by omega)
    · have := hin (i + 1) h1; push_cast at this; exact this
  have lab : Lab c' := fun i => hX (hc _)
  have sq : Sq l' := summable_of_ne_finset_zero (s := (range n).map e) fun i hi => by
    rw [hout i hi]; norm_num
  have eN : N l' = ∑ i ∈ range n, l i ^ 2 := by
    unfold N
    rw [tsum_eq_sum (s := (range n).map e) fun i hi => by rw [hout i hi]; norm_num, sum_map]
    exact sum_congr rfl fun i hi => by
      change l' (i + 1) ^ 2 = _; rw [hin i (mem_range.1 hi)]
  have eQ : Q c' l' = ∑ i ∈ range n,
      (d (c i) (c (i + 1)) * l i ^ 2 + s (c (i + 1)) * (l i * l (i + 1))) := by
    unfold Q
    rw [tsum_eq_sum (s := (range n).map e) fun i hi => by simp [q, hout i hi], sum_map]
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.1 hi
    change q c' l' (i + 1) = _
    have c1 : c' ((i : ℤ) + 1 - 1) = c i := by simp only [c']; congr 1; omega
    have c2 : c' ((i : ℤ) + 1) = c (i + 1) := by simp only [c']; congr 1; omega
    rw [q, hin i hi, hin' i hi, c1, c2]
  rw [← eN, ← eQ]
  rcases h with h | h
  · refine (Q_le_of_monotone lab sq fun x y hxy => ?_).trans
      (mul_le_mul_of_nonneg_right hm (N_nonneg _))
    exact Nat.le_induction (P := fun k _ => k ≤ n → c (min x.toNat n) ≤ c k) (fun _ => le_rfl)
      (fun k _ ih hk => (ih (by omega)).trans (h k (by omega))) (min y.toNat n) (by omega)
      (min_le_right _ _)
  · refine hB c' ⟨fun x y hxy => ?_, fun i => hc _⟩ l' sq
    exact Nat.le_induction (P := fun k _ => k ≤ n → c k ≤ c (min x.toNat n)) (fun _ => le_rfl)
      (fun k _ ih hk => (h k (by omega)).trans (ih (by omega))) (min y.toNat n) (by omega)
      (min_le_right _ _)

section Order

variable [LinearOrder ι]

/-- The support of a monotone coupling. -/
def Mono (θ : ι → ι → ℝ) : Prop :=
  ∀ a b a' b', 0 < θ a b → 0 < θ a' b' → a < a' → b ≤ b'

omit [Fintype ι] in
/-- Every path in the support of a monotone coupling is monotone or antitone. -/
theorem Mono.path {θ : ι → ι → ℝ} (h : Mono θ) {γ : ℕ → ι} {n : ℕ}
    (hγ : ∀ j < n, 0 < θ (γ j) (γ (j + 1))) :
    (∀ j < n, γ j ≤ γ (j + 1)) ∨ ∀ j < n, γ (j + 1) ≤ γ j := by
  have : (∀ j < n, γ j = γ (j + 1)) ∨
      (∃ a, a < γ n ∧ 0 < θ a (γ n) ∧ ∀ j < n, γ j ≤ γ (j + 1)) ∨
      (∃ a, γ n < a ∧ 0 < θ a (γ n) ∧ ∀ j < n, γ (j + 1) ≤ γ j) := by
    induction n with
    | zero => exact Or.inl fun j hj => by omega
    | succ n ih =>
      have hn := hγ n (by omega)
      rcases ih fun j hj => hγ j (by omega) with h0 | ⟨a, ha, ht, h0⟩ | ⟨a, ha, ht, h0⟩
      · rcases lt_trichotomy (γ n) (γ (n + 1)) with h1 | h1 | h1
        · refine Or.inr (Or.inl ⟨γ n, h1, hn, fun j hj => ?_⟩)
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
          exacts [(h0 j hj).le, h1.le]
        · refine Or.inl fun j hj => ?_
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
          exacts [h0 j hj, h1]
        · refine Or.inr (Or.inr ⟨γ n, h1, hn, fun j hj => ?_⟩)
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
          exacts [(h0 j hj).ge, h1.le]
      · have h1 := h _ _ _ _ ht hn ha
        have h2 : ∀ j < n + 1, γ j ≤ γ (j + 1) := fun j hj => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
          exacts [h0 j hj, h1]
        rcases eq_or_lt_of_le h1 with h3 | h3
        · exact Or.inr (Or.inl ⟨a, h3 ▸ ha, h3 ▸ ht, h2⟩)
        · exact Or.inr (Or.inl ⟨γ n, h3, hn, h2⟩)
      · have h1 := h _ _ _ _ hn ht ha
        have h2 : ∀ j < n + 1, γ (j + 1) ≤ γ j := fun j hj => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
          exacts [h0 j hj, h1]
        rcases eq_or_lt_of_le h1 with h3 | h3
        · exact Or.inr (Or.inr ⟨a, h3 ▸ ha, h3 ▸ ht, h2⟩)
        · exact Or.inr (Or.inr ⟨γ n, h3, hn, h2⟩)
  rcases this with h | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩
  exacts [Or.inl fun j hj => (h j hj).le, Or.inl h, Or.inr h]

/-- The bound for a monotone coupling with positive marginals. -/
theorem Phi_le_of_mono {X : Set ℝ} (hX : X ⊆ Set.Icc (-1) 1) {m : ℝ} (hm : 1 / 4 ≤ m)
    (hB : Bd (Cls X) m) {x : ι → ℝ} (hx : Monotone x) (hxX : ∀ i, x i ∈ X) {θ : ι → ι → ℝ}
    (h0 : ∀ a b, 0 ≤ θ a b) (h1 : ∑ a, ∑ b, θ a b = 1) (hR : ∀ a, 0 < rowm θ a)
    (hC : ∀ a, 0 < colm θ a) (hM : Mono θ) : Phi x θ ≤ m := by
  set D := ∑ a, ∑ b, d (x a) (x b) * θ a b with hD
  set S := ∑ c, s (x c) * √(rowm θ c * colm θ c) with hS
  have pp0 (n : ℕ) (γ : ℕ → ι) : 0 ≤ pp θ n γ :=
    mul_nonneg (hR _).le (prod_nonneg fun j _ => div_nonneg (h0 _ _) (hR _).le)
  have kk0 (n : ℕ) (γ : ℕ → ι) : 0 ≤ kk θ n γ :=
    prod_nonneg fun j _ => div_nonneg (hR _).le (hC _).le
  -- one path
  have one (n : ℕ) (γ : ℕ → ι) :
      ∑ i ∈ range (n + 1), pp θ (n + 1) γ * kk θ i γ * d (x (γ i)) (x (γ (i + 1))) +
        ∑ i ∈ range n, pp θ (n + 1) γ * kk θ i γ *
          (s (x (γ (i + 1))) * √(rowm θ (γ (i + 1)) / colm θ (γ (i + 1)))) ≤
      m * ∑ i ∈ range (n + 1), pp θ (n + 1) γ * kk θ i γ := by
    by_cases hγ : ∀ j < n + 1, 0 < θ (γ j) (γ (j + 1))
    · let l : ℕ → ℝ := fun i => if i < n + 1 then √(pp θ (n + 1) γ * kk θ i γ) else 0
      have hl2 (i : ℕ) (hi : i < n + 1) : l i ^ 2 = pp θ (n + 1) γ * kk θ i γ := by
        simp only [l, if_pos hi]; exact Real.sq_sqrt (mul_nonneg (pp0 _ _) (kk0 _ _))
      have := finite_chain hX hm hB (n := n + 1) (c := fun i => x (γ i)) (l := l)
        (fun i => hxX _) (by simp [l]) ((hM.path hγ).imp (fun h j hj => hx (h j hj))
          fun h j hj => hx (h j hj))
      rw [sum_add_distrib, sum_range_succ (fun i => s (x (γ (i + 1))) * (l i * l (i + 1)))] at this
      have e0 : l (n + 1) = 0 := by simp [l]
      rw [e0, mul_zero, mul_zero, add_zero] at this
      refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
      · congr 1
        · exact sum_congr rfl fun i hi => by rw [hl2 i (mem_range.1 hi)]; ring
        · refine sum_congr rfl fun i hi => ?_
          have hi := mem_range.1 hi
          have : l (i + 1) = l i * √(rowm θ (γ (i + 1)) / colm θ (γ (i + 1))) := by
            simp only [l, if_pos (show i < n + 1 by omega), if_pos (show i + 1 < n + 1 by omega)]
            rw [kk_succ, ← mul_assoc, Real.sqrt_mul (mul_nonneg (pp0 _ _) (kk0 _ _))]
          rw [this, ← hl2 i (by omega)]; ring
      · exact congrArg _ (sum_congr rfl fun i hi => hl2 i (mem_range.1 hi))
    · push_neg at hγ
      obtain ⟨j, hj, hz⟩ := hγ
      have : pp θ (n + 1) γ = 0 := by
        unfold pp
        rw [prod_eq_zero (mem_range.2 hj) (by rw [le_antisymm hz (h0 _ _), zero_div]), mul_zero]
      simp [this]
  -- all paths
  have all (n : ℕ) : (n + 1) * D + n * S ≤ m * (n + 1) := by
    have := psum_mono (n := n + 1) (one n)
    rw [psum_add, psum_mul, psum_sum, psum_sum, psum_sum] at this
    have e1 (i : ℕ) (hi : i ∈ range (n + 1)) :
        psum (n + 1) (fun γ => pp θ (n + 1) γ * kk θ i γ * d (x (γ i)) (x (γ (i + 1)))) = D := by
      rw [psum_pair hR hC (mem_range.1 hi) fun a b => d (x a) (x b)]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => mul_comm _ _
    have e2 (i : ℕ) (hi : i ∈ range n) : psum (n + 1) (fun γ => pp θ (n + 1) γ * kk θ i γ *
        (s (x (γ (i + 1))) * √(rowm θ (γ (i + 1)) / colm θ (γ (i + 1))))) = S := by
      rw [psum_pair hR hC (by have := mem_range.1 hi; omega)
        fun _ b => s (x b) * √(rowm θ b / colm θ b), sum_comm]
      refine sum_congr rfl fun b _ => ?_
      rw [← sum_mul]
      change colm θ b * _ = _
      have hc := hC b
      have : √(rowm θ b * colm θ b) = colm θ b * √(rowm θ b / colm θ b) := by
        rw [show rowm θ b * colm θ b = colm θ b ^ 2 * (rowm θ b / colm θ b) by field_simp,
          Real.sqrt_mul (by positivity), Real.sqrt_sq hc.le]
      rw [this]; ring
    have e3 (i : ℕ) (hi : i ∈ range (n + 1)) :
        psum (n + 1) (fun γ => pp θ (n + 1) γ * kk θ i γ) = 1 := by
      have := psum_pair hR hC (mem_range.1 hi) fun _ _ => (1 : ℝ)
      simpa [h1] using this
    rw [sum_congr rfl e1, sum_congr rfl e2, sum_congr rfl e3] at this
    simpa using this
  by_contra hlt
  push_neg at hlt
  have hpos : 0 < D + S - m := by change m < D + S at hlt; linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (S / (D + S - m))
  rw [div_lt_iff₀ hpos] at hn
  have := all n
  nlinarith

/-- For given marginals some monotone coupling is at least as good. -/
theorem exists_mono {x : ι → ℝ} (hx : StrictMono x) {θ₀ : ι → ι → ℝ} (h0 : ∀ a b, 0 ≤ θ₀ a b) :
    ∃ θ : ι → ι → ℝ, (∀ a b, 0 ≤ θ a b) ∧ rowm θ = rowm θ₀ ∧ colm θ = colm θ₀ ∧ Mono θ ∧
      Phi x θ₀ ≤ Phi x θ := by
  classical
  let K : Set (ι → ι → ℝ) := {θ | (∀ a b, 0 ≤ θ a b) ∧ rowm θ = rowm θ₀ ∧ colm θ = colm θ₀}
  let f : (ι → ι → ℝ) → ℝ := fun θ => ∑ a, ∑ b, x a * x b * θ a b
  have hK : IsCompact K := by
    refine (isCompact_univ_pi fun a : ι => isCompact_univ_pi fun _ : ι =>
      isCompact_Icc (a := (0 : ℝ)) (b := rowm θ₀ a)).of_isClosed_subset ?_ ?_
    · have h1 : IsClosed {θ : ι → ι → ℝ | ∀ a b, 0 ≤ θ a b} := by
        simp only [Set.setOf_forall]
        exact isClosed_iInter fun a => isClosed_iInter fun b =>
          isClosed_le continuous_const (by fun_prop)
      refine h1.inter ((isClosed_eq ?_ continuous_const).inter (isClosed_eq ?_ continuous_const))
      · unfold rowm; fun_prop
      · unfold colm; fun_prop
    · rintro θ ⟨h1, h2, -⟩ a - b -
      refine ⟨h1 a b, ?_⟩
      rw [← h2]
      exact single_le_sum (f := fun b => θ a b) (fun b _ => h1 a b) (mem_univ b)
  obtain ⟨θ, ⟨p0, pR, pC⟩, hmax⟩ := hK.exists_isMaxOn ⟨θ₀, h0, rfl, rfl⟩
    (show ContinuousOn f K by unfold f; fun_prop)
  have hsum (g : ι → ι → ℝ) (h : ι → ℝ) : ∑ a, ∑ b, h a * g a b = ∑ a, h a * rowm g a := by
    simp only [rowm, mul_sum]
  have hsum' (g : ι → ι → ℝ) (h : ι → ℝ) : ∑ a, ∑ b, h b * g a b = ∑ b, h b * colm g b := by
    rw [sum_comm]; simp only [colm, mul_sum]
  have hPhi (g : ι → ι → ℝ) : Phi x g = f g + (∑ a, (x a / 2 - 1) * rowm g a) -
      (∑ b, x b / 2 * colm g b) + ∑ c, s (x c) * √(rowm g c * colm g c) := by
    rw [← hsum, ← hsum']
    unfold Phi
    congr 1
    simp only [f, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by unfold d; ring
  refine ⟨θ, p0, pR, pC, ?_, ?_⟩
  · intro a b a' b' hab hab' haa
    by_contra hbb
    push_neg at hbb
    let u : ι → ℝ := Pi.single a 1 - Pi.single a' 1
    let v : ι → ℝ := Pi.single b' 1 - Pi.single b 1
    have us : ∑ i, u i = 0 := by simp [u, sum_sub_distrib]
    have vs : ∑ i, v i = 0 := by simp [v, sum_sub_distrib]
    have ux : ∑ i, x i * u i = x a - x a' := by
      simp [u, mul_sub, sum_sub_distrib, Pi.single_apply]
    have vx : ∑ i, x i * v i = x b' - x b := by
      simp [v, mul_sub, sum_sub_distrib, Pi.single_apply]
    set δ := min (θ a b) (θ a' b')
    have hδ : 0 < δ := lt_min hab hab'
    let θ' : ι → ι → ℝ := fun i j => θ i j + δ * (u i * v j)
    have h' : θ' ∈ K := by
      refine ⟨fun i j => ?_, ?_, ?_⟩
      · have e1 : δ ≤ θ a b := min_le_left _ _
        have e2 : δ ≤ θ a' b' := min_le_right _ _
        have e3 := p0 i j
        simp only [θ', u, v, Pi.sub_apply, Pi.single_apply]
        by_cases i1 : i = a
        · subst i1
          rw [if_pos rfl, if_neg haa.ne]
          by_cases j1 : j = b
          · subst j1; rw [if_neg hbb.ne', if_pos rfl]; linarith
          · rw [if_neg j1]; split_ifs <;> linarith
        · rw [if_neg i1]
          by_cases i2 : i = a'
          · subst i2
            rw [if_pos rfl]
            by_cases j1 : j = b'
            · subst j1; rw [if_pos rfl, if_neg hbb.ne]; linarith
            · rw [if_neg j1]; split_ifs <;> linarith
          · rw [if_neg i2]; linarith
      · rw [← pR]; funext i
        simp only [rowm, θ', sum_add_distrib, ← mul_sum, vs, mul_zero, add_zero]
      · rw [← pC]; funext j
        simp only [colm, θ', sum_add_distrib, ← mul_sum, ← sum_mul, us, zero_mul, mul_zero,
          add_zero]
    have hle : f θ' ≤ f θ := hmax h'
    have he : f θ' = f θ + δ * ((x a - x a') * (x b' - x b)) := by
      rw [← ux, ← vx, sum_mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by simp only [θ']; ring
    have : 0 < (x a - x a') * (x b' - x b) :=
      mul_pos_of_neg_of_neg (sub_neg.2 (hx haa)) (sub_neg.2 (hx hbb))
    nlinarith [mul_pos hδ this]
  · rw [hPhi, hPhi, pR, pC]
    have : f θ₀ ≤ f θ := hmax (show θ₀ ∈ K from ⟨h0, rfl, rfl⟩)
    linarith

/-- The value of a table is at most the bound for decreasing chains with the same labels. -/
theorem Phi_le [Nonempty ι] {X : Set ℝ} (hX : X ⊆ Set.Icc (-1) 1) {m : ℝ} (hm : 1 / 4 ≤ m)
    (hB : Bd (Cls X) m) {x : ι → ℝ} (hx : StrictMono x) (hxX : ∀ i, x i ∈ X) {θ : ι → ι → ℝ}
    (h0 : ∀ a b, 0 ≤ θ a b) (h1 : ∑ a, ∑ b, θ a b = 1) : Phi x θ ≤ m := by
  set k : ℝ := (Fintype.card ι : ℝ)
  have hk : 0 < k := by simp only [k]; exact_mod_cast Fintype.card_pos
  let μ : ℝ → ι → ι → ℝ := fun e a b => (1 - e) * θ a b + e / (k * k)
  have hc : Continuous fun e => Phi x (μ e) := by
    unfold Phi rowm colm; simp only [μ]; fun_prop
  have h2 : ∀ e ∈ Set.Ioo (0 : ℝ) 1, Phi x (μ e) ≤ m := fun e he => by
    have hμ : ∀ a b, 0 < μ e a b := fun a b =>
      add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [he.2]) (h0 a b))
        (div_pos he.1 (by positivity))
    obtain ⟨θ', p0, pR, pC, pM, hle⟩ := exists_mono hx fun a b => (hμ a b).le
    refine hle.trans (Phi_le_of_mono hX hm hB hx.monotone hxX p0 ?_ ?_ ?_ pM)
    · change ∑ a, rowm θ' a = 1
      rw [pR]
      simp only [rowm, μ, sum_add_distrib, ← mul_sum, h1, sum_const, card_univ, nsmul_eq_mul]
      change (1 - e) * 1 + k * (k * (e / (k * k))) = 1
      field_simp; ring
    · intro a; rw [pR]; exact sum_pos (fun b _ => hμ a b) univ_nonempty
    · intro a; rw [pC]; exact sum_pos (fun b _ => hμ b a) univ_nonempty
  have h3 : Tendsto (fun e => Phi x (μ e)) (𝓝[>] 0) (𝓝 (Phi x (μ 0))) :=
    (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have h4 : μ 0 = θ := by funext a b; simp [μ]
  rw [h4] at h3
  exact le_of_tendsto h3 (mem_of_superset (Ioo_mem_nhdsGT one_pos) h2)

end Order

end

end MIPStar.I3322
