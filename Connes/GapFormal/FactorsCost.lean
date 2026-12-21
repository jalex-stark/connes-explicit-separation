import Connes.GapFormal.FactorsSample
import Connes.GapFormal.Branch
import Connes.Dinur.BridgeJoin.Side

/-! PRODUCT_CODE.md §2, power.tex lem:expose. Use the gap of this coordinate alone. -/
noncomputable section
namespace MIPStar.GapFormal.Independent
open Finset
open scoped Classical
set_option maxHeartbeats 1000000

variable {n : ℕ} {X Y A B : Fin n → Type}

section
open Connes.Dinur.Bridge Connes.Dinur.BridgeJoin Finset Function

section
variable {ι κ D : Type} {i j : Fin n}
open scoped MatrixOrder

/-- Vary only the left question of a single coordinate. -/
def row (i : Fin n) (m : Sample X Y → D) (z : Sample X Y) (x : X i) :=
  m (update z i (x,(z i).2))

/-- Vary only the right question of a single coordinate. -/
def col (i : Fin n) (m : Sample X Y → D) (z : Sample X Y) (y : Y i) :=
  m (update z i ((z i).1,y))

/-- The left slice ignores a simultaneous right update. -/
lemma LeftAt.row_eq {m : Sample X Y → D} (h : LeftAt i m) (z : Sample X Y) (x : X i) (y : Y i) :
    m (update z i (x,y)) = row i m z x := h z x y _

/-- The right slice ignores a simultaneous left update. -/
lemma RightAt.col_eq {m : Sample X Y → D} (h : RightAt i m) (z : Sample X Y) (x : X i) (y : Y i) :
    m (update z i (x,y)) = col i m z y := h z x _ y

variable [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (A i)]
  [∀ i, Fintype (B i)] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
  {G : ∀ i, Game (X i) (Y i) (A i) (B i)} (ψ : ι × κ → ℂ)
  {M : Sample X Y → Op ι} {N : Sample X Y → Op κ}

/-- Difference of the two signed entropies in lem:expose at one summary label. -/
def potential (G : ∀ i, Game (X i) (Y i) (A i) (B i)) (ψ : ι × κ → ℂ)
    (M : Sample X Y → Op ι) (N : Sample X Y → Op κ) :=
  joint G ψ (fun z => entropy (M z)) N - joint G ψ M (fun z => entropy (N z))

omit [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] in
/-- Taking operator entropy preserves left dependence. -/
lemma LeftAt.ent {M : Sample X Y → Op ι} (h : LeftAt i M) :
    LeftAt i (fun z => entropy (M z)) := fun z x y y' => congrArg entropy (h z x y y')

omit [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] in
/-- Taking operator entropy preserves right dependence. -/
lemma RightAt.ent {N : Sample X Y → Op κ} (h : RightAt i N) :
    RightAt i (fun z => entropy (N z)) := fun z x x' y => congrArg entropy (h z x x' y)

variable [∀ i, Nonempty (X i)] [∀ i, Nonempty (Y i)]

/-- The averaged local costs equal the difference of the two erasure potentials. -/
lemma potential_step (ht : ∀ i, (G i).total ≠ 0) (hL : LeftAt i M) (hR : RightAt i N) :
    expect G (fun z => leftCost (G i) ψ (row i M z) (col i N z) +
      rightCost (G i) ψ (row i M z) (col i N z)) =
    potential G ψ M (eraseR G i N) - potential G ψ (eraseL G i M) N := by
  unfold potential
  rw [joint_eraseR G ψ ht hL.ent, joint_eraseL G ψ ht _ hR.ent]
  have h (m : Sample X Y → Op ι) (k : Sample X Y → Op κ) :
      joint G ψ m k =
        expect G (fun z => avg (G i) (fun x y => pair ψ (m (update z i (x,y)))
          (k (update z i (x,y))))) := (resample G ht i _).symm
  simp only [h, eraseL, eraseR, update_self, update_idem]
  simp only [hL.row_eq, hR.col_eq,
    leftCost, rightCost, expect_add, expect_sub]
  ring

omit [DecidableEq ι] [DecidableEq κ] [∀ i, Nonempty (X i)] [∀ i, Nonempty (Y i)] in
/-- Resampling a coordinate preserves the joint expectation of the two slices. -/
lemma joint_rows (ht : ∀ i, (G i).total ≠ 0) (hL : LeftAt i M) (hR : RightAt i N) :
    expect G (fun z => avg (G i) (fun x y => pair ψ (row i M z x) (col i N z y))) =
      joint G ψ M N := by
  simpa only [hL.row_eq, hR.col_eq, joint] using
    resample G ht i (fun z => pair ψ (M z) (N z))

omit [DecidableEq ι] [DecidableEq κ] [∀ i, Nonempty (X i)] [∀ i, Nonempty (Y i)] in
/-- Averaging the fresh loss of the slices gives the loss on that coordinate. -/
lemma miss_rows (ht : ∀ i, (G i).total ≠ 0) (e : A i → Sample X Y → Op ι)
    (f : B i → Sample X Y → Op κ)
    (he : ∀ a, LeftAt i (e a)) (hf : ∀ b, RightAt i (f b)) :
    expect G (fun z => fresh (G i) ψ (fun x a => row i (e a) z x) (fun y b => col i (f b) z y)) =
      miss G ψ i e f := by
  unfold miss
  rw [← resample G ht i (fun z => ∑ a, ∑ b, if (G i).V (z i).1 (z i).2 a b then 0
    else pair ψ (e a z) (f b z))]
  simp only [fresh, update_self, (he _).row_eq, (hf _).col_eq]

variable [∀ i, Nonempty (A i)] [∀ i, Nonempty (B i)]

/-- One tested summary and one untested coordinate. No conditioning on success occurs. -/
theorem transition {ρ δ a : ℝ} (ht : ∀ i, (G i).total ≠ 0)
    (hq : ∀ i, (G i).qValue ≤ 1 - δ) (hd : 0 ≤ δ) (mc : ∀ i, Correlation (G i) ρ)
    (hr : 0 ≤ ρ) (hu : ρ < 1) (ha : 0 < a) (hb : a ≤ 1)
    (hL : LeftAt i M) (hR : RightAt i N)
    (e : A i → Sample X Y → Op ι) (f : B i → Sample X Y → Op κ)
    (he : ∀ a, LeftAt i (e a)) (hf : ∀ b, RightAt i (f b))
    (ep : ∀ a z, 0 ≤ e a z) (fp : ∀ b z, 0 ≤ f b z)
    (et : ∀ z, ∑ a, e a z = M z) (ft : ∀ z, ∑ b, f b z = N z) :
    (1-ρ) * (a*(1-a)*δ * joint G ψ M N - (1-a)*miss G ψ i e f) ≤
      a * (potential G ψ M (eraseR G i N) - potential G ψ (eraseL G i M) N) := by
  have step := expect_mono G fun z : Sample X Y =>
    branch_bound (ht i) (hq i) hd (mc i) hr hu ha hb ψ (row i M z) (col i N z)
      (fun x a => row i (e a) z x) (fun y b => col i (f b) z y)
      (fun _ _ => ep _ _) (fun _ _ => fp _ _) (fun _ => et _) (fun _ => ft _)
  rw [expect_scale, expect_sub, expect_scale, expect_scale, expect_scale,
    potential_step ψ ht hL hR, joint_rows ψ ht hL hR, miss_rows ψ ht e f he hf] at step
  exact step

end

/-! PRODUCT_CODE.md §2, power.tex lem:expose. Ordered conditional averages. -/
section
open scoped MatrixOrder
set_option maxHeartbeats 1000000

variable {ι κ K : Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
  (G : ∀ i, Game (X i) (Y i) (A i) (B i)) {i : Fin n}

/-- Hide the left questions in a list by averaging the last position first. -/
def firstFlag [∀ i, Nonempty (X i)] (l : List (Fin n)) (M : Sample X Y → Op ι) :=
  l.foldr (eraseL G) M

/-- Hide the right questions in a list by averaging the first position first. -/
def lastFlag [∀ i, Nonempty (Y i)] (l : List (Fin n)) (N : Sample X Y → Op κ) :=
  l.foldl (fun H i => eraseR G i H) N

variable {M : Sample X Y → Op ι} {N : Sample X Y → Op κ}

/-- The first flag preserves left dependence outside the erased list. -/
lemma LeftAt.first [∀ i, Nonempty (X i)] (l : List (Fin n)) (h : LeftAt i M) (hi : i ∉ l) :
    LeftAt i (firstFlag G l M) := by
  induction l with
  | nil => exact h
  | cons j l ih =>
    simp only [List.mem_cons, not_or] at hi
    exact (ih hi.2).erase G hi.1

/-- Left erasure commutes with summing a decomposition. -/
lemma erased_sumL [∀ i, Nonempty (X i)] [Fintype K]
    (i : Fin n) (m : K → Sample X Y → Op ι) (h : ∀ z, ∑ k, m k z = M z)
    (z : Sample X Y) : ∑ k, eraseL G i (m k) z = eraseL G i M z := by
  simp only [eraseL, mix_sum, h]

/-- Right erasure commutes with summing a decomposition. -/
lemma erased_sumR [∀ i, Nonempty (Y i)] [Fintype K]
    (i : Fin n) (m : K → Sample X Y → Op κ) (h : ∀ z, ∑ k, m k z = N z)
    (z : Sample X Y) : ∑ k, eraseR G i (m k) z = eraseR G i N z := by
  simp only [eraseR, mix_sum, h]

/-- Summation commutes with the successive left erasures. -/
lemma first_sum [∀ i, Nonempty (X i)] [Fintype K] (l : List (Fin n))
    (m : K → Sample X Y → Op ι) (h : ∀ z, ∑ k, m k z = M z)
    (z : Sample X Y) : ∑ k, firstFlag G l (m k) z = firstFlag G l M z := by
  induction l generalizing z with
  | nil => exact h z
  | cons i l ih =>
    exact erased_sumL G i (fun k => firstFlag G l (m k)) ih z

/-- Summation commutes with the successive right erasures. -/
lemma last_sum [∀ i, Nonempty (Y i)] [Fintype K] (l : List (Fin n))
    (m : K → Sample X Y → Op κ) (h : ∀ z, ∑ k, m k z = N z)
    (z : Sample X Y) : ∑ k, lastFlag G l (m k) z = lastFlag G l N z := by
  induction l generalizing m N with
  | nil => exact h z
  | cons i l ih =>
    exact ih (fun k => eraseR G i (m k)) (erased_sumR G i m h)

/-- Successive left averages preserve the identity. -/
lemma first_one [∀ i, Nonempty (X i)] [DecidableEq ι] (l : List (Fin n)) :
    firstFlag G l (fun _ => (1 : Op ι)) = fun _ => 1 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change eraseL G i (firstFlag G l _) = _
    rw [ih]
    funext z
    rw [eraseL, mix, ← sum_smul, leftLaw, posterior_total, one_smul]

/-- Successive right averages preserve the identity. -/
lemma last_one [∀ i, Nonempty (Y i)] [DecidableEq κ] (l : List (Fin n)) :
    lastFlag G l (fun _ => (1 : Op κ)) = fun _ => 1 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have hi : eraseR G i (fun _ => (1 : Op κ)) = fun _ => 1 := by
      funext z
      rw [eraseR, mix, ← sum_smul, rightLaw, posterior_total, one_smul]
    change lastFlag G l (eraseR G i _) = _
    rw [hi, ih]

variable [∀ i, Fintype (A i)] [∀ i, Fintype (B i)] [Fintype ι] [Fintype κ]

/-- The first flag of a positive family is positive. -/
lemma first_pos [DecidableEq ι] [∀ i, Nonempty (X i)] (l : List (Fin n)) (h : ∀ z, 0 ≤ M z) :
    ∀ z, 0 ≤ firstFlag G l M z := by
  induction l with
  | nil => exact h
  | cons i l ih =>
    intro z
    exact mix_nn (left_nn (G i) _) _ fun _ => ih _

/-- A conditional right average preserves positivity. -/
lemma eraseR_pos [DecidableEq κ] [∀ i, Nonempty (Y i)] (h : ∀ z, 0 ≤ N z) :
    ∀ z, 0 ≤ eraseR G i N z := fun _ => mix_nn (right_nn (G i) _) _ fun _ => h _

/-- The last flag of a positive family is positive. -/
lemma last_pos [DecidableEq κ] [∀ i, Nonempty (Y i)] (l : List (Fin n)) (h : ∀ z, 0 ≤ N z) :
    ∀ z, 0 ≤ lastFlag G l N z := by
  induction l generalizing N with
  | nil => exact h
  | cons i l ih => exact ih (eraseR_pos G h)

variable (ψ : ι × κ → ℂ)

/-- Left averaging along the list preserves the joint expectation against a right family. -/
lemma joint_first [∀ i, Nonempty (X i)] (ht : ∀ i, (G i).total ≠ 0) (l : List (Fin n))
    (M : Sample X Y → Op ι) (h : ∀ j ∈ l, RightAt j N) :
    joint G ψ (firstFlag G l M) N = joint G ψ M N := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    exact (joint_eraseL G ψ ht _ (h i (List.mem_cons_self ..))).trans
      (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

/-- Right averaging along the list preserves the joint expectation against a left family. -/
lemma joint_last [∀ i, Nonempty (Y i)] (ht : ∀ i, (G i).total ≠ 0) (l : List (Fin n))
    (h : ∀ j ∈ l, LeftAt j M) (N : Sample X Y → Op κ) :
    joint G ψ M (lastFlag G l N) = joint G ψ M N := by
  induction l generalizing N with
  | nil => rfl
  | cons i l ih =>
    exact (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) (eraseR G i N)).trans
      (joint_eraseR G ψ ht (h i (List.mem_cons_self ..)) N)

/-- Left averaging outside the tested coordinate preserves its expected loss. -/
lemma miss_first [∀ i, Nonempty (X i)] (ht : ∀ i, (G i).total ≠ 0) (l : List (Fin n)) (hi : i ∉ l)
    (e : A i → Sample X Y → Op ι) (f : B i → Sample X Y → Op κ)
    (h : ∀ j ∈ l, ∀ b, RightAt j (f b)) :
    miss G ψ i (fun a => firstFlag G l (e a)) f = miss G ψ i e f := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.mem_cons, not_or] at hi
    exact (miss_eraseL G ψ ht (Ne.symm hi.1) (fun a => firstFlag G l (e a)) f
      (h j (List.mem_cons_self ..))).trans
      (ih hi.2 fun k hk => h k (List.mem_cons_of_mem _ hk))

end

end

/-! PRODUCT_CODE.md §2, power.tex lem:expose. Telescope one matched summary. -/
section
open Connes.Dinur.Bridge Finset
open scoped MatrixOrder
set_option maxHeartbeats 1600000

variable {ι κ : Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] [∀ i, Fintype (A i)]
  [∀ i, Fintype (B i)]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [∀ i, Nonempty (X i)] [∀ i, Nonempty (Y i)] [∀ i, Nonempty (A i)] [∀ i, Nonempty (B i)]

/-- Sum the costs for one matched summary. The right effects change by conditional averaging in
the recursive call, which preserves every later single-position rejection (lem:expose). -/
theorem telescope {G : ∀ i, Game (X i) (Y i) (A i) (B i)} {ρ δ a : ℝ} (ht : ∀ i, (G i).total ≠ 0)
    (hq : ∀ i, (G i).qValue ≤ 1 - δ) (hd : 0 ≤ δ) (mc : ∀ i, Correlation (G i) ρ)
    (hr : 0 ≤ ρ) (hu : ρ < 1) (ha : 0 < a) (hb : a ≤ 1)
    (ψ : ι × κ → ℂ) (l : List (Fin n)) (hl : l.Nodup)
    (M : Sample X Y → Op ι) (N : Sample X Y → Op κ)
    (e : ∀ i, A i → Sample X Y → Op ι) (f : ∀ i, B i → Sample X Y → Op κ)
    (hL : ∀ i ∈ l, LeftAt i M) (hR : ∀ i ∈ l, RightAt i N)
    (he : ∀ i ∈ l, ∀ j a, LeftAt i (e j a)) (hf : ∀ i ∈ l, ∀ j b, RightAt i (f j b))
    (ep : ∀ j a z, 0 ≤ e j a z) (fp : ∀ j b z, 0 ≤ f j b z)
    (et : ∀ j z, ∑ a, e j a z = M z) (ft : ∀ j z, ∑ b, f j b z = N z) :
    (1-ρ) * (a*(1-a)*δ * l.length * joint G ψ M N -
      (1-a) * ∑ i ∈ l.toFinset, miss G ψ i (e i) (f i)) ≤
    a * (potential G ψ M (lastFlag G l N) - potential G ψ (firstFlag G l M) N) := by
  induction l generalizing N f with
  | nil => simp [firstFlag, lastFlag]
  | cons i l ih =>
    obtain ⟨hi, hnd⟩ := List.nodup_cons.mp hl
    have hi' : i ∈ i :: l := List.mem_cons_self ..
    have mem (j) (h : j ∈ l) : j ∈ i :: l := List.mem_cons_of_mem _ h
    have ne (j) (h : j ∈ l) : j ≠ i := fun hj => hi (hj ▸ h)
    have h₁ := transition ψ ht hq hd mc hr hu ha hb
      ((hL i hi').first G l hi) (hR i hi')
      (fun x => firstFlag G l (e i x)) (f i)
      (fun x => (he i hi' i x).first G l hi) (hf i hi' i)
      (fun x => first_pos G l (ep i x)) (fp i)
      (first_sum G l (e i) (et i)) (ft i)
    rw [joint_first G ψ ht l M (fun j hj => hR j (mem j hj)),
      miss_first G ψ ht l hi (e i) (f i) (fun j hj => hf j (mem j hj) i)] at h₁
    have h₂ := ih hnd (eraseR G i N) (fun j b => eraseR G i (f j b))
      (fun j hj => hL j (mem j hj))
      (fun j hj => (hR j (mem j hj)).erase G (ne j hj))
      (fun j hj => he j (mem j hj))
      (fun j hj d b => (hf j (mem j hj) d b).erase G (ne j hj))
      (fun j b => eraseR_pos G (fp j b)) (fun j => erased_sumR G i (f j) (ft j))
    have hs : (∑ j ∈ l.toFinset, miss G ψ j (e j) (fun b => eraseR G i (f j b))) =
        ∑ j ∈ l.toFinset, miss G ψ j (e j) (f j) := by
      refine sum_congr rfl fun j hj => ?_
      exact miss_eraseR G ψ ht (Ne.symm (ne j (List.mem_toFinset.mp hj)))
        (e j) (f j) (he i hi' j)
    rw [joint_eraseR G ψ ht (hL i hi') N, hs] at h₂
    rw [List.length_cons, Nat.cast_succ, List.toFinset_cons,
      sum_insert (show i ∉ l.toFinset by simpa using hi)]
    change _ ≤ a * (potential G ψ M (lastFlag G l (eraseR G i N)) -
      potential G ψ (eraseL G i (firstFlag G l M)) N)
    linarith only [h₁, h₂]

end

/-! PRODUCT_CODE.md §2, power.tex lem:expose. Two end potentials. -/
section
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin Finset
open scoped MatrixOrder
set_option maxHeartbeats 1000000

variable {ι κ K : Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
  [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Fintype K]
  (G : ∀ i, Game (X i) (Y i) (A i) (B i)) (ψ : ι × κ → ℂ)
  (M : K → Sample X Y → Op ι) (N : K → Sample X Y → Op κ)

/-- Summing the matched trace-functional weights uses only one side of the matching. -/
lemma marginal_r (ht : ∀ i, (G i).total ≠ 0) (hψ : BridgeJoin.sq ψ = 1)
    (hN : ∀ z, ∑ k, N k z = 1) :
    ∑ k, joint G ψ (fun _ => 1) (N k) = 1 := by
  unfold joint
  rw [← expect_sum G (fun z k => pair ψ 1 (N k z))]
  simp_rw [← pair_sum_r, hN, pair_one, hψ, expect_const G ht]

/-- The left marginal probabilities of a complete measurement sum to one. -/
lemma marginal_l (ht : ∀ i, (G i).total ≠ 0) (hψ : BridgeJoin.sq ψ = 1)
    (hM : ∀ z, ∑ k, M k z = 1) :
    ∑ k, joint G ψ (M k) (fun _ => 1) = 1 := by
  unfold joint
  rw [← expect_sum G (fun z k => pair ψ (M k z) 1)]
  simp_rw [← pair_sum_l, hM, pair_one, hψ, expect_const G ht]

/-- Bound the potential with entropy on the left by the tangent at p and zero. -/
lemma potential_left (ht : ∀ i, (G i).total ≠ 0) (hψ : BridgeJoin.sq ψ = 1)
    (mp : ∀ k z, 0 ≤ M k z) (np : ∀ k z, 0 ≤ N k z)
    (hM : ∀ z, ∑ k, M k z = 1) (hN : ∀ z, ∑ k, N k z = 1)
    {p m : ℝ} (hp : 0 < p) (hmass : ∑ k, joint G ψ (M k) (N k) = m) :
    (∑ k, joint G ψ (fun z => entropy (M k z)) (N k)) ∈ Set.Icc ((Real.log p+1)*m-p) 0 := by
  constructor
  · have h (k : K) :
        (Real.log p + 1) * joint G ψ (M k) (N k) - p * joint G ψ (fun _ => 1) (N k) ≤
        joint G ψ (fun z => entropy (M k z)) (N k) := by
      unfold joint
      rw [← expect_scale, ← expect_scale G p, ← expect_sub]
      apply expect_mono
      intro z
      simpa only [pair_sub_l, pair_smul_l] using
        pair_le_l ψ (entropy_tangent (mp k z) hp) (np k z)
    have hh := sum_le_sum (s := univ) fun k _ => h k
    rw [sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hmass,
      marginal_r G ψ N ht hψ hN] at hh
    linarith only [hh]
  · apply sum_nonpos
    intro k _
    have h (z : Sample X Y) : M k z ≤ 1 :=
      (single_le_sum (f := fun j => M j z) (fun j _ => mp j z) (mem_univ k)).trans_eq (hM z)
    unfold joint
    apply le_trans _ (expect_const G (n := n) ht 0).le
    apply expect_mono
    intro z
    exact (pair_le_l ψ (entropy_nonpos (mp k z) (h z)) (np k z)).trans_eq (by simp [pair])

/-- Bound the potential with entropy on the right by the tangent at p and zero. -/
lemma potential_right (ht : ∀ i, (G i).total ≠ 0) (hψ : BridgeJoin.sq ψ = 1)
    (mp : ∀ k z, 0 ≤ M k z) (np : ∀ k z, 0 ≤ N k z)
    (hM : ∀ z, ∑ k, M k z = 1) (hN : ∀ z, ∑ k, N k z = 1)
    {p m : ℝ} (hp : 0 < p) (hmass : ∑ k, joint G ψ (M k) (N k) = m) :
    (∑ k, joint G ψ (M k) (fun z => entropy (N k z))) ∈ Set.Icc ((Real.log p+1)*m-p) 0 := by
  constructor
  · have h (k : K) :
        (Real.log p + 1) * joint G ψ (M k) (N k) - p * joint G ψ (M k) (fun _ => 1) ≤
        joint G ψ (M k) (fun z => entropy (N k z)) := by
      unfold joint
      rw [← expect_scale, ← expect_scale G p, ← expect_sub]
      apply expect_mono
      intro z
      simpa only [pair_sub_r, pair_smul_r] using
        pair_le_r ψ (mp k z) (entropy_tangent (np k z) hp)
    have hh := sum_le_sum (s := univ) fun k _ => h k
    rw [sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hmass,
      marginal_l G ψ M ht hψ hM] at hh
    linarith only [hh]
  · apply sum_nonpos
    intro k _
    have h (z : Sample X Y) : N k z ≤ 1 :=
      (single_le_sum (f := fun j => N j z) (fun j _ => np j z) (mem_univ k)).trans_eq (hN z)
    unfold joint
    apply le_trans _ (expect_const G (n := n) ht 0).le
    apply expect_mono
    intro z
    exact (pair_le_r ψ (mp k z) (entropy_nonpos (np k z) (h z))).trans_eq (by simp [pair])

/-- All matched potential differences lie between the tangent at p and its negative. -/
theorem potential_bounds (ht : ∀ i, (G i).total ≠ 0) (hψ : BridgeJoin.sq ψ = 1)
    (mp : ∀ k z, 0 ≤ M k z) (np : ∀ k z, 0 ≤ N k z)
    (hM : ∀ z, ∑ k, M k z = 1) (hN : ∀ z, ∑ k, N k z = 1)
    {p m : ℝ} (hp : 0 < p) (hmass : ∑ k, joint G ψ (M k) (N k) = m) :
    (∑ k, potential G ψ (M k) (N k)) ∈ Set.Icc ((Real.log p+1)*m-p) (-((Real.log p+1)*m-p)) := by
  obtain ⟨h₁,h₂⟩ := potential_left G ψ M N ht hψ mp np hM hN hp hmass
  obtain ⟨h₃,h₄⟩ := potential_right G ψ M N ht hψ mp np hM hN hp hmass
  unfold potential
  rw [sum_sub_distrib]
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

end

/-! PRODUCT_CODE.md §2, power.tex lem:expose. Both entropy charges summed across labels. -/
section
open Connes.Dinur Connes.Dinur.Bridge Finset
open scoped MatrixOrder
set_option maxHeartbeats 1200000

variable {ι κ K : Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
  [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Fintype K]
  [∀ i, Nonempty (X i)] [∀ i, Nonempty (Y i)] {G : ∀ i, Game (X i) (Y i) (A i) (B i)}
  (ψ : ι × κ → ℂ) (M : K → Sample X Y → Op ι) (N : K → Sample X Y → Op κ)

/-- Both endpoint entropy contributions use the same match probability m.
The tangent point p need not equal m, so the bound also applies to masks of
mass zero (costrest.tex, eq:inspect). -/
theorem flag_budget (ht : ∀ i, (G i).total ≠ 0) (hψ : BridgeJoin.sq ψ = 1) (l : List (Fin n))
    (hL : ∀ i ∈ l, ∀ k, LeftAt i (M k)) (hR : ∀ i ∈ l, ∀ k, RightAt i (N k))
    (mp : ∀ k z, 0 ≤ M k z) (np : ∀ k z, 0 ≤ N k z)
    (hM : ∀ z, ∑ k, M k z = 1) (hN : ∀ z, ∑ k, N k z = 1)
    {p m : ℝ} (hp : 0 < p) (hmass : ∑ k, joint G ψ (M k) (N k) = m) :
    (∑ k, (potential G ψ (M k) (lastFlag G l (N k)) -
      potential G ψ (firstFlag G l (M k)) (N k))) ≤ 2*(p-(Real.log p+1)*m) := by
  have hl := potential_bounds G ψ (fun k => firstFlag G l (M k)) N ht hψ
    (fun k => first_pos G l (mp k)) np
    (fun z => (first_sum G l M hM z).trans (congrFun (first_one G l) z)) hN hp
    ((sum_congr rfl fun k _ => joint_first G ψ ht l (M k) (fun i hi => hR i hi k)).trans hmass)
  have hr := potential_bounds G ψ M (fun k => lastFlag G l (N k)) ht hψ
    mp (fun k => last_pos G l (np k)) hM
    (fun z => (last_sum G l N hN z).trans (congrFun (last_one G l) z)) hp
    ((sum_congr rfl fun k _ => joint_last G ψ ht l (fun i hi => hL i hi k) (N k)).trans hmass)
  rw [sum_sub_distrib]
  linarith only [hl.1,hr.2]

variable [∀ i, Nonempty (A i)] [∀ i, Nonempty (B i)] {ρ δ a : ℝ}

/-- Sum the one-label telescope and use the matched entropy budget. -/
theorem matching_exposure (ht : ∀ i, (G i).total ≠ 0) (hq : ∀ i, (G i).qValue ≤ 1 - δ) (hd : 0 ≤ δ)
    (mc : ∀ i, Correlation (G i) ρ) (hr : 0 ≤ ρ) (hu : ρ < 1) (ha : 0 < a) (hb : a ≤ 1)
    (hψ : BridgeJoin.sq ψ = 1) (l : List (Fin n)) (hl : l.Nodup)
    (e : K → ∀ i, A i → Sample X Y → Op ι) (f : K → ∀ i, B i → Sample X Y → Op κ)
    (hL : ∀ i ∈ l, ∀ k, LeftAt i (M k)) (hR : ∀ i ∈ l, ∀ k, RightAt i (N k))
    (mp : ∀ k z, 0 ≤ M k z) (np : ∀ k z, 0 ≤ N k z)
    (hM : ∀ z, ∑ k, M k z = 1) (hN : ∀ z, ∑ k, N k z = 1)
    (he : ∀ i ∈ l, ∀ k j u, LeftAt i (e k j u)) (hf : ∀ i ∈ l, ∀ k j v, RightAt i (f k j v))
    (ep : ∀ k j u z, 0 ≤ e k j u z) (fp : ∀ k j v z, 0 ≤ f k j v z)
    (et : ∀ k j z, ∑ u, e k j u z = M k z) (ft : ∀ k j z, ∑ v, f k j v z = N k z)
    {p : ℝ} (hp : 0 < p) (hmass : ∑ k, joint G ψ (M k) (N k) = p) :
    (1-ρ) * (a*(1-a)*δ*l.length*p -
      (1-a) * ∑ i ∈ l.toFinset, ∑ k, miss G ψ i (e k i) (f k i)) ≤
    a * (2*p*(-Real.log p)) := by
  have h := sum_le_sum (s := univ) fun k _ =>
    telescope ht hq hd mc hr hu ha hb ψ l hl (M k) (N k) (e k) (f k)
      (fun i hi => hL i hi k) (fun i hi => hR i hi k)
      (fun i hi => he i hi k) (fun i hi => hf i hi k) (ep k) (fp k) (et k) (ft k)
  rw [← Finset.mul_sum,sum_sub_distrib,← Finset.mul_sum,hmass,
    ← Finset.mul_sum,sum_comm (s := univ) (t := l.toFinset),← Finset.mul_sum] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    ((flag_budget ψ M N ht hψ l hL hR mp np hM hN hp hmass).trans_eq (by ring)) ha.le)

end

end MIPStar.GapFormal.Independent
