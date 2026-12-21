import LeanMipstar.Game.Basic
import Connes.LowerBd.FiveCert0
import Connes.LowerBd.FiveCert1
import Connes.LowerBd.FiveCert

/-!
# Alphabet-size and communication lower bounds for perfect separations

Proves the ternary (3 questions require ≥ 4 answers), binary (2 answers require
≥ 6 questions), elementary (≥ 3 questions, ≥ 2 answers), local-product (≥ 12),
total-size (≥ 144), real-bit, and fixed-width bit (≥ 8) lower bounds for any
finite game `C` with `C.coValue = 1` and `C.qValue < 1`.
-/

namespace MIPStar.LowerBd

open scoped InnerProductSpace
open Finset
noncomputable section

/-! ## Positive forms, effects, rows, and signed observables -/

section Forms

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Real bilinear form of an operator. -/
def bil (T : H →L[ℂ] H) (u v : H) : ℝ := (⟪u, T v⟫_ℂ).re

/-- Squared seminorm for a positive operator. -/
def sq (T : H →L[ℂ] H) (u : H) : ℝ := bil T u u

theorem sq_id (u : H) : sq 1 u = ‖u‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) u

theorem sq_pos {T : H →L[ℂ] H} (h : T.IsPositive) (u : H) : 0 ≤ sq T u :=
  h.re_inner_nonneg_right u

theorem sum_bil_op {ι : Type*} [Fintype ι] (F : ι → H →L[ℂ] H) (u v : H) :
    ∑ i, bil (F i) u v = bil (∑ i, F i) u v := by
  simp only [bil, ContinuousLinearMap.sum_apply, inner_sum, Complex.re_sum]

theorem sq_sum {ι : Type*} [Fintype ι] (T : ι → H →L[ℂ] H) (u : H) :
    ∑ i, sq (T i) u = sq (∑ i, T i) u := sum_bil_op T u u

theorem bil_sum {ι : Type*} [Fintype ι] (T : H →L[ℂ] H) (u : H) (v : ι → H) :
    ∑ i, bil T u (v i) = bil T u (∑ i, v i) := by
  simp only [bil, map_sum, inner_sum, Complex.re_sum]

theorem bil_symm {T : H →L[ℂ] H} (h : T.IsPositive) (u v : H) : bil T u v = bil T v u := by
  unfold bil; rw [← h.inner_left_eq_inner_right, ← inner_conj_symm, Complex.conj_re]

theorem bil_add (T : H →L[ℂ] H) (u v z : H) : bil T u (v + z) = bil T u v + bil T u z := by
  simp only [bil, map_add, inner_add_right, Complex.add_re]

theorem bil_sub (T : H →L[ℂ] H) (u v z : H) : bil T u (v - z) = bil T u v - bil T u z := by
  simp only [bil, map_sub, inner_sub_right, Complex.sub_re]

theorem bil_add_left (T : H →L[ℂ] H) (x y z : H) : bil T (x + y) z = bil T x z + bil T y z := by
  simp only [bil, inner_add_left, Complex.add_re]

theorem bil_sub_left (T : H →L[ℂ] H) (x y z : H) : bil T (x - y) z = bil T x z - bil T y z := by
  simp only [bil, inner_sub_left, Complex.sub_re]

theorem bil_smul (T : H →L[ℂ] H) (u v : H) (t : ℝ) : bil T u ((t : ℂ) • v) = t * bil T u v := by
  simp only [bil, map_smul, inner_smul_right, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

theorem sq_smul (T : H →L[ℂ] H) (u : H) (t : ℝ) : sq T ((t : ℂ) • u) = t ^ 2 * sq T u := by
  simp only [sq, bil, map_smul, inner_smul_right, inner_smul_left, Complex.conj_ofReal,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, pow_two, mul_assoc]

theorem sq_add {T : H →L[ℂ] H} (h : T.IsPositive) (u v : H) :
    sq T (u + v) = sq T u + sq T v + 2 * bil T u v := by
  unfold sq
  rw [bil_add, bil_symm h (u + v) u, bil_symm h (u + v) v, bil_add, bil_add, bil_symm h v u]; ring

theorem sq_sub {T : H →L[ℂ] H} (h : T.IsPositive) (u v : H) :
    sq T (u - v) = sq T u + sq T v - 2 * bil T u v := by
  have e : u - v = u + ((-1 : ℝ) : ℂ) • v := by simp [sub_eq_add_neg]
  rw [e, sq_add h, sq_smul, bil_smul]; ring

theorem young {T : H →L[ℂ] H} (ht : T.IsPositive) (u v : H) (r : ℝ) :
    2 * r * bil T u v ≤ sq T u + r ^ 2 * sq T v := by
  have h := sq_pos ht (u - (r : ℂ) • v); rw [sq_sub ht, sq_smul, bil_smul] at h; linarith only [h]

/-- Conditions on one positive contraction. -/
structure Effect (P : H →L[ℂ] H) : Prop where
  pos : P.IsPositive
  le : P ≤ 1

/-- The signed observable for an effect. -/
def signed (P : H →L[ℂ] H) : H →L[ℂ] H := P + P - 1

theorem signed_apply (P : H →L[ℂ] H) (u : H) : signed P u = P u + P u - u := rfl

theorem signed_symm {T P : H →L[ℂ] H} (p : Effect P) (e : Commute P T) (u v : H) :
    bil T (signed P u) v = bil T u (signed P v) := by
  have h : P (T v) = T (P v) := congrArg (fun S : H →L[ℂ] H => S v) e.eq
  simp only [bil, signed_apply, map_sub, map_add, inner_sub_left, inner_add_left,
    inner_sub_right, inner_add_right, p.pos.inner_left_eq_inner_right, h]

variable [CompleteSpace H]

theorem positive_one : (1 : H →L[ℂ] H).IsPositive :=
  (ContinuousLinearMap.nonneg_iff_isPositive _).mp zero_le_one

theorem sq_mono {T S : H →L[ℂ] H} (h : T ≤ S) (v : H) : sq T v ≤ sq S v := by
  have hx := sq_pos ((ContinuousLinearMap.nonneg_iff_isPositive _).mp (sub_nonneg.mpr h)) v
  simp only [sq, bil, ContinuousLinearMap.sub_apply, inner_sub_right, Complex.sub_re] at hx
  exact sub_nonneg.mp hx

theorem Effect.prod {P F : H →L[ℂ] H} (p : Effect P) (f : F.IsPositive) (e : Commute P F) :
    (P * F).IsPositive :=
  (ContinuousLinearMap.nonneg_iff_isPositive _).mp <|
    Commute.mul_nonneg ((ContinuousLinearMap.nonneg_iff_isPositive _).mpr p.pos)
      ((ContinuousLinearMap.nonneg_iff_isPositive _).mpr f) e

theorem Effect.prod_le {P F : H →L[ℂ] H} (p : Effect P) (f : F.IsPositive) (e : Commute P F) :
    P * F ≤ F := by
  have h := Commute.mul_nonneg (sub_nonneg.mpr p.le)
    ((ContinuousLinearMap.nonneg_iff_isPositive _).mpr f) ((Commute.one_left F).sub_left e)
  rwa [sub_mul, one_mul, sub_nonneg] at h

theorem Effect.sandwich {P F : H →L[ℂ] H} (p : Effect P) (f : F.IsPositive) (e : Commute P F)
    (u : H) : sq F (P u) ≤ sq (P * F) u := by
  have h := p.prod_le (p.prod f e) ((Commute.refl P).mul_right e)
  have eq : P (F u) = F (P u) := congrArg (fun T : H →L[ℂ] H => T u) e.eq
  refine le_trans (le_of_eq ?_) (sq_mono h u)
  change (⟪P u, F (P u)⟫_ℂ).re = (⟪u, P (P (F u))⟫_ℂ).re
  rw [p.pos.inner_left_eq_inner_right, eq]

theorem Effect.contract {P : H →L[ℂ] H} (p : Effect P) (u : H) : sq 1 (P u) ≤ sq P u := by
  simpa only [mul_one] using p.sandwich positive_one (Commute.one_right P) u

theorem Effect.affine {P F : H →L[ℂ] H} (p : Effect P) (f : F.IsPositive) (e : Commute P F)
    (u : H) {s : ℝ} (hs : 0 ≤ s) : sq F (u + (s : ℂ) • P u) ≤ (1 + s) ^ 2 * sq F u := by
  have hb : bil F u (P u) = sq (P * F) u := by rw [e.eq]; rfl
  have h := (p.sandwich f e u).trans (sq_mono (p.prod_le f e) u)
  rw [sq_add f, sq_smul, bil_smul, hb]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg s),
    mul_le_mul_of_nonneg_left (sq_mono (p.prod_le f e) u) hs]

/-- Symmetry and contraction in a possibly degenerate positive form. -/
structure Good (T X : H →L[ℂ] H) : Prop where
  symm : ∀ u v, bil T (X u) v = bil T u (X v)
  contract : ∀ u, sq T (X u) ≤ sq T u

theorem signed_good {T P : H →L[ℂ] H} (p : Effect P) (ht : T.IsPositive) (e : Commute P T) :
    Good T (signed P) := by
  refine ⟨signed_symm p e, fun u => ?_⟩
  have he : bil T u (P u) = sq (P * T) u := by rw [e.eq]; rfl
  rw [signed_apply, sq_sub ht, sq_add ht, bil_symm ht (P u + P u) u, bil_add, he]
  have h := p.sandwich ht e u; unfold sq at *; linarith only [h]

/-- One POVM, indexed independently of the other measurements. -/
structure Row (A : Type*) [Fintype A] (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  op : A → H →L[ℂ] H
  pos : ∀ a, (op a).IsPositive
  total : ∑ a, op a = 1

theorem Row.effect {A : Type*} [Fintype A] (R : Row A H) (a : A) : Effect (R.op a) :=
  ⟨R.pos a, R.total ▸ single_le_sum (fun a _ =>
    (ContinuousLinearMap.nonneg_iff_isPositive _).mpr (R.pos a)) (mem_univ a)⟩

theorem Row.sum_apply {A : Type*} [Fintype A] (R : Row A H) (u : H) : ∑ a, R.op a u = u := by
  rw [← ContinuousLinearMap.sum_apply, R.total]; rfl

theorem Row.energy {A : Type*} [Fintype A] (R : Row A H) (u : H) :
    ∑ a, sq 1 (R.op a u) ≤ sq 1 u := by
  have h := sum_le_sum (s := univ) fun a _ => (R.effect a).contract u
  rwa [sq_sum, R.total] at h

end Forms

/-! ## Quantitative three-row obstruction and ledgers -/

section Three

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private def test (K : ℝ) (T : H →L[ℂ] H) (v w z : H) : ℝ :=
  2 * K * (sq T v + sq T w + sq T z) - (K - 1) * sq T (v + w + z)

private theorem test_sum {ι : Type*} [Fintype ι] (K : ℝ) (T : ι → H →L[ℂ] H) (v w z : H) :
    ∑ i, test K (T i) v w z = test K (∑ i, T i) v w z := by
  simp only [test, sum_sub_distrib, ← mul_sum, sum_add_distrib, sq_sum]

private theorem test_left {T : H →L[ℂ] H} (ht : T.IsPositive) {K : ℝ} (hk : 0 ≤ K)
    (v w z : H) : -(K ^ 2 * sq T v) ≤ test K T v w z := by
  have h := sq_pos ht (v + w + z - (K : ℂ) • v)
  rw [sq_sub ht, sq_smul, bil_smul, bil_symm ht _ v, bil_add, bil_add, sq_add ht, sq_add ht,
    bil_symm ht (v + w) z, bil_add, bil_symm ht z v, bil_symm ht z w] at h
  have h' := sq_pos ht (w - z); rw [sq_sub ht] at h'
  rw [test, sq_add ht, sq_add ht, bil_symm ht (v + w) z, bil_add, bil_symm ht z v, bil_symm ht z w]
  change 0 ≤ _ + K ^ 2 * sq T v - 2 * (K * (sq T v + _ + _)) at h
  linarith only [h, mul_nonneg hk h', mul_nonneg hk (sq_pos ht v)]

private theorem test_middle {T : H →L[ℂ] H} (ht : T.IsPositive) {K : ℝ} (hk : 0 ≤ K)
    (v w z : H) : -(K ^ 2 * sq T w) ≤ test K T v w z := by
  simpa only [test, add_comm w v, add_comm (sq T w) (sq T v)] using test_left ht hk w v z

private theorem test_right {T : H →L[ℂ] H} (ht : T.IsPositive) {K : ℝ} (hk : 0 ≤ K)
    (v w z : H) : -(K ^ 2 * sq T z) ≤ test K T v w z := by
  simpa only [test, add_assoc z v w, add_assoc (sq T z) (sq T v) (sq T w),
    add_comm z (v + w), add_comm (sq T z) (sq T v + sq T w)] using test_left ht hk z v w

variable [CompleteSpace H]
variable {A B C D Y : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype Y]

private def liftVec (R : Row C H) (s : ℝ) (c : C) (x : H) : H := x + (s : ℂ) • R.op c x

private theorem lift_sum (Q : Row B H) (R : Row C H) (s : ℝ) (c : C) (x : H) :
    ∑ b, liftVec R s c (Q.op b x) = liftVec R s c x := by
  simp only [liftVec, sum_add_distrib, ← smul_sum, ← map_sum, Q.sum_apply]

private theorem lift_energy (R : Row C H) (s : ℝ) (x : H) :
    ∑ c, sq 1 (liftVec R s c x) =
      (Fintype.card C + 2 * s) * sq 1 x + s ^ 2 * (∑ c, sq 1 (R.op c x)) := by
  simp only [liftVec, sq_add positive_one, sq_smul, bil_smul, sum_add_distrib, ← mul_sum,
    bil_sum, R.sum_apply, sum_const, card_univ, nsmul_eq_mul]
  unfold sq; ring

private theorem double_energy (Q : Row B H) (R : Row C H) (s : ℝ) (hs : 0 ≤ s)
    (u : H) (hu : sq 1 u = 1) :
    ∑ c, ∑ b, sq 1 (liftVec R s c (Q.op b u)) ≤ Fintype.card C + 2 * s + s ^ 2 := by
  rw [sum_comm]
  calc _ ≤ ∑ b, (Fintype.card C + 2 * s + s ^ 2) * sq 1 (Q.op b u) :=
      sum_le_sum fun b _ => by
        rw [lift_energy, add_mul (_ + _) (s ^ 2)]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (R.energy _) (sq_nonneg s))
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_of_le_one_right (by positivity) ((Q.energy u).trans hu.le)

private def totalTest (Q : Row B H) (R : Row C H) (K s : ℝ) (u : H) : ℝ :=
  ∑ c, ∑ b, test K 1 u (liftVec R s c (Q.op b u)) ((s : ℂ) • R.op c u)

private theorem test_identity (Q : Row B H) (R : Row C H) (K s : ℝ) (u : H) (hu : sq 1 u = 1) :
    totalTest Q R K s u =
      2 * K * Fintype.card B * (Fintype.card C + s ^ 2 * (∑ c, sq 1 (R.op c u))) -
      (K - 1) * (Fintype.card B + 2) * (Fintype.card C + 2 * s + s ^ 2 * (∑ c, sq 1 (R.op c u))) +
      (K + 1) * (∑ c, ∑ b, sq 1 (liftVec R s c (Q.op b u))) := by
  have hshift (v : H) (w : B → H) (hw : ∑ b, w b = v) :
      ∑ b, sq 1 (v + w b) = (Fintype.card B + (2 : ℝ)) * sq 1 v + ∑ b, sq 1 (w b) := by
    simp only [sq_add positive_one, sum_add_distrib, ← mul_sum, bil_sum, hw, sum_const,
      card_univ, nsmul_eq_mul]; unfold sq; ring
  have hrow (c : C) : ∑ b, test K 1 u (liftVec R s c (Q.op b u)) ((s : ℂ) • R.op c u) =
      2 * K * Fintype.card B * (sq 1 u + sq 1 ((s : ℂ) • R.op c u)) -
      (K - 1) * (Fintype.card B + 2) * sq 1 (u + (s : ℂ) • R.op c u) +
      (K + 1) * ∑ b, sq 1 (liftVec R s c (Q.op b u)) := by
    have hs (b : B) : u + liftVec R s c (Q.op b u) + (s : ℂ) • R.op c u =
        (u + (s : ℂ) • R.op c u) + liftVec R s c (Q.op b u) := add_right_comm _ _ _
    simp only [test, hs, sum_sub_distrib, ← mul_sum, sum_add_distrib,
      hshift (u + (s : ℂ) • R.op c u) _ (lift_sum Q R s c u), sum_const, card_univ, nsmul_eq_mul]; ring
  unfold totalTest; rw [sum_congr rfl fun c _ => hrow c]
  have hz := lift_energy R s u
  simp only [liftVec] at hz
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sq_smul, hz, hu, sum_const,
    card_univ, nsmul_eq_mul, mul_one]

private theorem ternary_deficit (Q : Row B H) (R : Row C H) (u : H) (hu : sq 1 u = 1)
    (hm : Fintype.card B ≤ 3) (hn : Fintype.card C ≤ 3) :
    totalTest Q R 66 2 u ≤ -66 := by
  rw [test_identity Q R 66 2 u hu]
  have hsc : 2 * (2 : ℝ) ≤ Fintype.card C + 2 ^ 2 * (∑ c, sq 1 (R.op c u)) := by
    have h := sum_nonneg (s := univ) fun c _ => sq_pos positive_one (u - ((2 : ℝ) : ℂ) • R.op c u)
    simp only [sq_sub positive_one, sq_smul, bil_smul, sum_sub_distrib, sum_add_distrib,
      ← mul_sum, bil_sum, R.sum_apply, sum_const, card_univ, nsmul_eq_mul] at h
    change 0 ≤ _ + _ - 2 * ((2 : ℝ) * sq 1 u) at h; rw [hu] at h; linarith only [h]
  have hmb : (Fintype.card B : ℝ) ≤ 3 := by exact_mod_cast hm
  have hnc : (Fintype.card C : ℝ) ≤ 3 := by exact_mod_cast hn
  have hlin : 0 ≤ (3 - (Fintype.card B : ℝ)) *
      ((66 + 1) * (Fintype.card C + 2 ^ 2 * ∑ c, sq 1 (R.op c u)) - (66 - 1) * (2 * 2)) :=
    mul_nonneg (sub_nonneg.mpr hmb) (by linarith only [hsc])
  linarith only [hlin, hnc, (R.energy u).trans hu.le, double_energy Q R 2 (by norm_num) u hu]

/-- One row coupled to Bob's measurement family, with an allowance for losing events. -/
structure Ledger (F : Y → Row D H) (L : ℝ) (A : Type*) [Fintype A] where
  row : Row A H
  comm : ∀ a y d, Commute (row.op a) ((F y).op d)
  cost : A → Y → D → ℝ
  nn : ∀ a y d, 0 ≤ cost a y d
  bound : ∑ a, ∑ y, ∑ d, cost a y d ≤ L

variable {F : Y → Row D H} {L : ℝ}

def Ledger.debit (P : Ledger F L A) (a : A) : ℝ := ∑ y, ∑ d, P.cost a y d

theorem Ledger.one_question (P : Ledger F L A) (a : A) (y : Y) :
    ∑ d, P.cost a y d ≤ P.debit a :=
  single_le_sum (f := fun z => ∑ d, P.cost a z d)
    (fun z _ => sum_nonneg fun d _ => P.nn a z d) (mem_univ y)

theorem Ledger.reply_cost (P : Ledger F L A) (a : A) (y : Y) : ∑ d, P.cost a y d ≤ L :=
  (P.one_question a y).trans ((single_le_sum (fun a _ => sum_nonneg fun y _ =>
    sum_nonneg fun d _ => P.nn a y d) (mem_univ a)).trans P.bound)

def Ledger.fails (P : Ledger F L A) (u : H) (a : A) (y : Y) (d : D) : Prop :=
  sq (P.row.op a * (F y).op d) u ≤ P.cost a y d

theorem Ledger.amp_le (P : Ledger F L A) {u : H} {a : A} {y : Y} {d : D} (h : P.fails u a y d) :
    sq ((F y).op d) (P.row.op a u) ≤ P.cost a y d :=
  ((P.row.effect a).sandwich ((F y).pos d) (P.comm a y d) u).trans h

private theorem cover_lower (P : Ledger F L A) (Q : Ledger F L B) (R : Ledger F L C)
    {K s : ℝ} (hk : 0 ≤ K) (hs : 0 ≤ s) (u : H)
    (ho : ∀ a b c, ∃ y, ∀ d, P.fails u a y d ∨ Q.fails u b y d ∨ R.fails u c y d) :
    -(K ^ 2 * ((Fintype.card B * (Fintype.card C : ℝ) +
        (1 + s) ^ 2 * Fintype.card A * Fintype.card C +
        s ^ 2 * Fintype.card A * Fintype.card B) * L)) ≤ totalTest Q.row R.row K s u := by
  have h1 (a : A) (b : B) (c : C) :
      -(K ^ 2 * (P.debit a + (1 + s) ^ 2 * Q.debit b + s ^ 2 * R.debit c)) ≤
        test K (P.row.op a) u (liftVec R.row s c (Q.row.op b u)) ((s : ℂ) • R.row.op c u) := by
    obtain ⟨y, hy⟩ := ho a b c
    have hd : ∀ d, -(K ^ 2 * (P.cost a y d + (1 + s) ^ 2 * Q.cost b y d + s ^ 2 * R.cost c y d)) ≤
        test K (P.row.op a * (F y).op d) u (liftVec R.row s c (Q.row.op b u)) ((s : ℂ) • R.row.op c u) := by
      intro d
      have ht := (P.row.effect a).prod ((F y).pos d) (P.comm a y d)
      have hf := (P.row.effect a).prod_le ((F y).pos d) (P.comm a y d)
      have ha := P.nn a y d
      have hb := mul_nonneg (sq_nonneg (1 + s)) (Q.nn b y d)
      have hc := mul_nonneg (sq_nonneg s) (R.nn c y d)
      rcases hy d with h | h | h
      · exact (neg_le_neg (mul_le_mul_of_nonneg_left (h.trans (by linarith only [hb, hc])) (sq_nonneg K))).trans
          (test_left ht hk _ _ _)
      · refine (neg_le_neg (mul_le_mul_of_nonneg_left ?_ (sq_nonneg K))).trans (test_middle ht hk _ _ _)
        exact ((sq_mono hf _).trans ((R.row.effect c).affine ((F y).pos d) (R.comm c y d) _ hs)).trans
          ((mul_le_mul_of_nonneg_left (Q.amp_le h) (sq_nonneg (1 + s))).trans (by linarith only [ha, hc]))
      · refine (neg_le_neg (mul_le_mul_of_nonneg_left ?_ (sq_nonneg K))).trans (test_right ht hk _ _ _)
        refine (sq_mono hf _).trans ?_; rw [sq_smul]
        exact (mul_le_mul_of_nonneg_left (R.amp_le h) (sq_nonneg s)).trans (by linarith only [ha, hb])
    have h := sum_le_sum (s := univ) fun d _ => hd d
    simp only [test_sum, ← mul_sum, (F y).total, mul_one, sum_neg_distrib, sum_add_distrib] at h
    exact (neg_le_neg (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (P.one_question a y)
      (mul_le_mul_of_nonneg_left (Q.one_question b y) (sq_nonneg (1 + s))))
      (mul_le_mul_of_nonneg_left (R.one_question c y) (sq_nonneg s))) (sq_nonneg K))).trans h
  have h := sum_le_sum (s := univ) fun c _ => sum_le_sum (s := univ) fun b _ =>
    sum_le_sum (s := univ) fun a _ => h1 a b c
  simp only [test_sum, P.row.total, sum_neg_distrib, ← mul_sum] at h
  refine (neg_le_neg (mul_le_mul_of_nonneg_left ?_ (sq_nonneg K))).trans h
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  have hP : ∑ a, P.debit a ≤ L := P.bound
  have hQ : ∑ b, Q.debit b ≤ L := Q.bound
  have hR : ∑ c, R.debit c ≤ L := R.bound
  linarith only [mul_le_mul_of_nonneg_left hP (by positivity : (0 : ℝ) ≤ Fintype.card C * (Fintype.card B : ℝ)),
    mul_le_mul_of_nonneg_left hQ (by positivity : (0 : ℝ) ≤ (1 + s) ^ 2 * Fintype.card A * Fintype.card C),
    mul_le_mul_of_nonneg_left hR (by positivity : (0 : ℝ) ≤ s ^ 2 * Fintype.card A * Fintype.card B)]

end Three

/-! ## Weighted games, row grouping, small-alphabet and ternary bounds -/

section GamesAndTernary

variable {X Y A B I : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype I]
variable {G : Game X Y A B} {W : ℝ} {p : Corr X Y A B}

/-- An actual deterministic winner for the trusted normalized score. -/
def Winner (G : Game X Y A B) : Prop :=
  ∃ (f : X → A) (g : Y → B), G.winProb (Game.detCorr f g) = 1

theorem Winner.values (h : Winner G) : G.cValue = 1 ∧ G.qValue = 1 := by
  obtain ⟨f, g, h⟩ := h
  have hc := h.ge.trans (G.le_cValue f g)
  exact ⟨G.cValue_le_one.antisymm hc, G.qValue_le_one.antisymm (hc.trans G.cValue_le_qValue)⟩

private def Bad (G : Game X Y A B) (x : X) (y : Y) (a : A) (b : B) : Prop :=
  0 < G.μ x y ∧ G.V x y a b = false

private theorem winner_of_safe (ht : G.total ≠ 0) (f : X → A) (g : Y → B)
    (h : ∀ x y, ¬ Bad G x y (f x) (g y)) : Winner G := by
  refine ⟨f, g, (G.winProb_detCorr f g).trans <| (sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_).trans (G.sum_μ ht)⟩
  rcases (G.μ_nonneg x y).eq_or_lt with hz | hp
  · simp only [← hz, zero_mul]
  · simp only [Bool.eq_true_of_not_eq_false fun e => h x y ⟨hp, e⟩, ite_true, mul_one]

private theorem no_weight (ht : G.total = 0) : G.coValue = 0 :=
  le_antisymm (G.coValue_le le_rfl fun _ _ _ _ _ => by simp [Game.winProb, Game.μ, ht]) G.coValue_nonneg

private theorem positive_total (h : G.coValue = 1) : G.total ≠ 0 :=
  fun ht => zero_ne_one ((no_weight ht).symm.trans h)

/-- Reciprocal lower bound on positive question probabilities. -/
structure Scale (G : Game X Y A B) (W : ℝ) : Prop where
  one : 1 ≤ W
  weight : ∀ x y, 0 < G.μ x y → 1 ≤ W * G.μ x y

omit [Fintype A] [Fintype B] in
theorem Scale.pos (hw : Scale G W) : 0 < W := zero_lt_one.trans_le hw.one

/-- An explicit scale for natural weights, ignoring indices outside the alphabets. -/
def scale (C : CGame) : ℝ := max 1 C.toGame.total

private theorem game_scale (C : CGame) : Scale C.toGame (scale C) := by
  refine ⟨le_max_left _ _, fun x y h => ?_⟩
  have ht : C.toGame.total ≠ 0 := fun he => by simp [Game.μ, he] at h
  have hp : 0 < C.toGame.w x y := lt_of_le_of_ne (C.toGame.w_nonneg x y) fun he => by
    rw [Game.μ, ← he, zero_div] at h; exact lt_irrefl _ h
  have hn : 1 ≤ C.toGame.w x y := by
    rw [CGame.toGame_w] at hp ⊢; exact_mod_cast (show 1 ≤ C.weight x y by exact_mod_cast hp)
  have he : C.toGame.w x y = C.toGame.total * C.toGame.μ x y := by rw [Game.μ]; field_simp
  exact (hn.trans_eq he).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h.le)

private def fee (G : Game X Y A B) (W : ℝ) (p : Corr X Y A B) (x : X) (a : A) (y : Y) (b : B) : ℝ :=
  W * (G.μ x y * (if G.V x y a b then 0 else p x y a b))

private theorem fee_nonneg (hw : Scale G W) (hp : p.IsProb) (x a y b) : 0 ≤ fee G W p x a y b :=
  mul_nonneg hw.pos.le (mul_nonneg (G.μ_nonneg x y) (by split; exacts [le_rfl, hp.nonneg x y a b]))

private theorem Bad.cover {x y a b} (h : Bad G x y a b) (hw : Scale G W) (hp : p.IsProb) :
    p x y a b ≤ fee G W p x a y b := by
  simp only [fee, h.2, Bool.false_eq_true, ↓reduceIte, ← mul_assoc]
  exact le_mul_of_one_le_left (hp.nonneg x y a b) (hw.weight x y h.1)

private theorem fees_total (hw : Scale G W) (hp : p.IsProb) :
    ∑ x, ∑ a, ∑ y, ∑ b, fee G W p x a y b ≤ W * (1 - G.winProb p) := by
  simp only [fee, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hw.pos.le
  rw [le_sub_iff_add_le, Game.winProb, ← sum_add_distrib]
  refine (sum_le_sum fun x _ => ?_).trans G.sum_μ_le_one
  rw [sum_comm, ← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  have he (a b) : (if G.V x y a b then 0 else p x y a b) + (if G.V x y a b then p x y a b else 0) =
      p x y a b := by split <;> simp
  simp only [← mul_sum, ← mul_add, ← sum_add_distrib, he, hp.sum_eq_one, mul_one, le_refl]

private def flip (G : Game X Y A B) : Game Y X B A where
  w y x := G.w x y
  w_nonneg y x := G.w_nonneg x y
  V y x b a := G.V x y a b

omit [Fintype A] [Fintype B] in
private theorem flip_μ (G : Game X Y A B) (x y) : (flip G).μ y x = G.μ x y := by
  have ht : (flip G).total = G.total := by unfold Game.total; rw [sum_comm]; rfl
  rw [Game.μ, ht]; rfl

omit [Fintype A] [Fintype B] in
private theorem Scale.flip (hw : Scale G W) : Scale (LowerBd.flip G) W :=
  ⟨hw.one, fun y x => by rw [flip_μ]; exact hw.weight x y⟩

private theorem Winner.back (h : Winner (flip G)) : Winner G := by
  obtain ⟨g, f, h⟩ := h
  refine ⟨f, g, ?_⟩
  rw [← h, Game.winProb_detCorr, Game.winProb_detCorr, sum_comm]
  simp only [flip_μ]; rfl

private theorem flip_one (h : G.coValue = 1) : (flip G).coValue = 1 := by
  refine (flip G).coValue_le_one.antisymm (h.ge.trans (G.coValue_le (flip G).coValue_nonneg fun H _ _ _ S => ?_))
  let R : CoStrategy Y X B A H :=
    ⟨S.ψ, S.norm_ψ, S.bob, S.alice, S.bob_pos, S.alice_pos, S.bob_sum, S.alice_sum, fun y x b a => (S.comm x y a b).symm⟩
  have hrc (x y a b) : R.corr y x b a = S.corr x y a b := by
    have e := congrArg (fun T : H →L[ℂ] H => T S.ψ) (S.comm x y a b)
    change S.alice x a (S.bob y b S.ψ) = S.bob y b (S.alice x a S.ψ) at e
    rw [CoStrategy.corr, CoStrategy.corr]; exact congrArg (fun z => (⟪S.ψ, z⟫_ℂ).re) e.symm
  have hsc : (flip G).winProb R.corr = G.winProb S.corr := by
    rw [Game.winProb, Game.winProb, sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [flip_μ, sum_comm]; simp only [hrc]; rfl
  rw [← hsc]; exact Game.le_coValue _ _

private theorem uniform_loss {M : ℝ} (hM : 1 ≤ M)
    (h : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (S : CoStrategy X Y A B H), 1 ≤ M * (1 - G.winProb S.corr)) :
    G.coValue ≤ 1 - 1 / M := by
  refine G.coValue_le (sub_nonneg.mpr (div_le_self zero_le_one hM)) fun H _ _ _ T => ?_
  rw [le_sub_comm, div_le_iff₀ (zero_lt_one.trans_le hM), mul_comm]; exact h H T

private theorem perfect_of_uniform_loss {M : ℝ} (hM : 1 ≤ M) (hc : G.coValue = 1)
    (h : Winner G ∨ G.coValue ≤ 1 - 1 / M) : Winner G :=
  h.resolve_right fun e => by rw [hc] at e; exact (sub_lt_self _ (one_div_pos.mpr (zero_lt_one.trans_le hM))).not_ge e

private theorem inhabited_of_perfect (h : G.coValue = 1) :
    Nonempty X ∧ Nonempty Y ∧ Nonempty A ∧ Nonempty B := by
  have ht := positive_total h
  have hx : Nonempty X := by by_contra he; haveI := not_nonempty_iff.mp he; exact ht (by simp [Game.total])
  have hy : Nonempty Y := by by_contra he; haveI := not_nonempty_iff.mp he; exact ht (by simp [Game.total])
  refine ⟨hx, hy, ?_⟩
  obtain ⟨x⟩ := hx; obtain ⟨y⟩ := hy
  by_contra hn
  suffices G.coValue ≤ 0 by linarith
  refine G.coValue_le le_rfl fun H _ _ _ S => ?_
  have hp := S.corr_isProb.sum_eq_one x y
  rcases not_and_or.mp hn with ha | hb <;> [haveI := not_nonempty_iff.mp ha; haveI := not_nonempty_iff.mp hb] <;> simp at hp

/-- Group Alice's answers on one question into classes with safe representatives. -/
private structure Labels (G : Game X Y A B) (x : X) (I : Type*) where
  key : A → I
  pick : I → A
  safe : ∀ a y b, Bad G x y (pick (key a)) b → Bad G x y a b

private def literal (G : Game X Y A B) (x : X) : Labels G x A := ⟨id, id, fun _ _ _ h => h⟩

private def groupSum {E : Type*} [AddCommMonoid E] (f : A → I) (v : A → E) (i : I) : E := by
  classical exact ∑ a, if f a = i then v a else 0

private theorem group_total {E : Type*} [AddCommMonoid E] (f : A → I) (v : A → E) :
    ∑ i, groupSum f v i = ∑ a, v a := by
  classical unfold groupSum; rw [sum_comm]; simp

private def bob {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : CoStrategy X Y A B H) (y : Y) : Row B H := ⟨S.bob y, S.bob_pos y, S.bob_sum y⟩

omit [Fintype X] [Fintype Y] in
private theorem unit_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : CoStrategy X Y A B H) : sq 1 S.ψ = 1 := by rw [sq_id, S.norm_ψ, one_pow]

private def account {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : CoStrategy X Y A B H) {x : X} (l : Labels G x I) (hw : Scale G W) :
    Ledger (bob S) (W * (1 - G.winProb S.corr)) I where
  row := {
    op := groupSum l.key (S.alice x)
    pos := fun i => (ContinuousLinearMap.nonneg_iff_isPositive _).mp <| sum_nonneg fun a _ => by
      split; exacts [(ContinuousLinearMap.nonneg_iff_isPositive _).mpr (S.alice_pos x a), le_rfl]
    total := (group_total _ _).trans (S.alice_sum x) }
  comm i y b := by
    classical unfold Commute SemiconjBy groupSum; rw [sum_mul, mul_sum]
    exact sum_congr rfl fun a _ => by split; exacts [S.comm x y a b, by rw [zero_mul, mul_zero]]
  cost i y b := groupSum l.key (fun a => fee G W S.corr x a y b) i
  nn i y b := sum_nonneg fun a _ => by split; exacts [fee_nonneg hw S.corr_isProb x a y b, le_rfl]
  bound := by
    rw [sum_comm]
    have h1 (y : Y) : ∑ i, ∑ b, groupSum l.key (fun a => fee G W S.corr x a y b) i =
        ∑ b, ∑ a, fee G W S.corr x a y b := by rw [sum_comm]; simp only [group_total]
    simp only [h1]
    refine le_trans (le_of_eq ?_) ((single_le_sum (fun x _ => sum_nonneg fun a _ => sum_nonneg fun y _ =>
      sum_nonneg fun b _ => fee_nonneg hw S.corr_isProb x a y b) (mem_univ x)).trans (fees_total hw S.corr_isProb))
    rw [sum_comm (s := (univ : Finset A))]; exact sum_congr rfl fun _ _ => sum_comm

private theorem account_fails {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : CoStrategy X Y A B H) {x : X} (l : Labels G x I) (hw : Scale G W) {i : I} {y : Y} {b : B}
    (h : Bad G x y (l.pick i) b) : (account S l hw).fails S.ψ i y b := by
  classical
  change sq (groupSum l.key (S.alice x) i * S.bob y b) S.ψ ≤ groupSum l.key (fun a => fee G W S.corr x a y b) i
  unfold groupSum; rw [sum_mul, ← sq_sum]
  refine sum_le_sum fun a _ => ?_
  by_cases e : l.key a = i
  · rw [if_pos e, if_pos e]; exact (l.safe a y b (e.symm ▸ h)).cover hw S.corr_isProb
  · rw [if_neg e, if_neg e, zero_mul]; simp [sq, bil]

private theorem blocked_list {K : Type*} {x : K → X} (hx : Function.Surjective x)
    (ht : G.total ≠ 0) (hn : ¬ Winner G) (a : K → A) :
    ∃ y, ∀ b, ∃ i, Bad G (x i) y (a i) b := by
  by_contra! h
  choose g hg using h
  have e : ∀ t, ∃ a, ∀ y, ¬ Bad G t y a (g y) := fun t => let ⟨i, hi⟩ := hx t; ⟨a i, fun y => hi ▸ hg y i⟩
  choose f hf using e
  exact hn (winner_of_safe ht f g hf)

private theorem cover_fin {n k : ℕ} (hp : 0 < n) (hn : n ≤ k) :
    ∃ f : Fin k → Fin n, Function.Surjective f :=
  ⟨fun i => ⟨min i.val (n - 1), by omega⟩, fun j => ⟨⟨j.val, by omega⟩, by simp only [Fin.ext_iff]; omega⟩⟩

private def pad {n k : ℕ} {G : Game X Y (Fin n) B} (hp : 0 < n) (hn : n ≤ k) (x : X) :
    Labels G x (Fin k) where
  key a := ⟨a.val, by omega⟩
  pick b := ⟨min b.val (n - 1), by omega⟩
  safe a y b h := by
    have he : (⟨min a.val (n - 1), by omega⟩ : Fin n) = a := by simp only [Fin.ext_iff]; omega
    rwa [he] at h

private theorem uniform_three {x : Fin 3 → X} (hx : Function.Surjective x) (hw : Scale G W)
    (ha : Fintype.card A ≤ 3) :
    Winner G ∨ G.coValue ≤ 1 - 1 / (924 * (max 1 (Fintype.card A : ℝ)) ^ 2 * W) := by
  by_cases hn : Winner G
  · exact .inl hn
  right
  have hM : 1 ≤ 924 * (max 1 (Fintype.card A : ℝ)) ^ 2 * W :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ (le_max_left _ _))) hw.one
  by_cases ht : G.total = 0
  · rw [no_weight ht]; exact sub_nonneg.mpr (div_le_self zero_le_one hM)
  refine uniform_loss hM fun H _ _ _ S => ?_
  have ho : ∀ a b c : A, ∃ y, ∀ d, (account S (literal G (x 0)) hw).fails S.ψ a y d ∨
      (account S (literal G (x 1)) hw).fails S.ψ b y d ∨ (account S (literal G (x 2)) hw).fails S.ψ c y d := by
    intro a b c
    obtain ⟨y, hy⟩ := blocked_list hx ht hn ![a, b, c]
    refine ⟨y, fun d => ?_⟩
    obtain ⟨i, hi⟩ := hy d
    fin_cases i
    · exact .inl (account_fails S _ hw hi)
    · exact .inr (.inl (account_fails S _ hw hi))
    · exact .inr (.inr (account_fails S _ hw hi))
  have h := (cover_lower _ _ _ (K := 66) (s := 2) (by norm_num) (by norm_num) S.ψ ho).trans
    (ternary_deficit _ _ _ (unit_sq S) ha ha)
  have h1 : 1 ≤ 924 * (Fintype.card A : ℝ) ^ 2 * W * (1 - G.winProb S.corr) := by linarith only [h]
  exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_max_right _ _) _) (by norm_num))
    hw.pos.le) (sub_nonneg.mpr (G.winProb_le_one S.corr_isProb)))

/-- Quantitative obstruction for all three-or-fewer question and answer sides. -/
theorem ternary_gap (C : CGame) (hx : C.nX ≤ 3) (ha : C.nA ≤ 3) :
    Winner C.toGame ∨ C.coValue ≤ 1 - 1 / (924 * (max 1 (C.nA : ℝ)) ^ 2 * scale C) := by
  by_cases he : C.nX = 0
  · right
    haveI : IsEmpty (Fin C.nX) := he.symm ▸ (inferInstance : IsEmpty (Fin 0))
    rw [CGame.coValue, no_weight (by simp [Game.total])]
    exact sub_nonneg.mpr (div_le_self zero_le_one (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (le_max_left _ _))) (game_scale C).one))
  obtain ⟨f, hf⟩ := cover_fin (Nat.pos_of_ne_zero he) hx
  simpa only [Fintype.card_fin, CGame.coValue] using
    uniform_three hf (game_scale C) (by simpa only [Fintype.card_fin] using ha)

/-- In a perfect separation, three questions on a side require at least four answers. -/
theorem three_needs_four (C : CGame) (hc : C.coValue = 1) (hq : C.qValue < 1) :
    (C.nX ≤ 3 → 4 ≤ C.nA) ∧ (C.nY ≤ 3 → 4 ≤ C.nB) := by
  have e := inhabited_of_perfect (G := C.toGame) hc
  have hM (k : ℕ) : 1 ≤ 924 * (max 1 (k : ℝ)) ^ 2 * scale C :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ (le_max_left _ _))) (game_scale C).one
  have hn : ¬ ((C.nX ≤ 3 ∧ C.nA ≤ 3) ∨ (C.nY ≤ 3 ∧ C.nB ≤ 3)) := by
    rintro (⟨hx, ha⟩ | ⟨hy, hb⟩)
    · obtain ⟨f, hf⟩ := cover_fin (Fin.pos_iff_nonempty.mpr e.1) hx
      exact hq.ne (perfect_of_uniform_loss (hM C.nA) hc
        (by simpa only [Fintype.card_fin] using uniform_three hf (game_scale C) (by simpa using ha))).values.2
    · obtain ⟨f, hf⟩ := cover_fin (Fin.pos_iff_nonempty.mpr e.2.1) hy
      exact hq.ne (Winner.back (perfect_of_uniform_loss (hM C.nB) (flip_one (G := C.toGame) hc)
        (by simpa only [Fintype.card_fin] using uniform_three hf (game_scale C).flip (by simpa using hb)))).values.2
  omega

/-- In particular, both orientations of the 3-by-2 answer pair need four questions each. -/
theorem small_answers_questions (C : CGame) (hc : C.coValue = 1) (hq : C.qValue < 1)
    (ha : C.nA ≤ 3) (hb : C.nB ≤ 3) : 4 ≤ C.nX ∧ 4 ≤ C.nY := by
  have h := three_needs_four C hc hq; omega

private theorem pair_winner {m : ℕ} {G : Game (Fin m) Y A B}
    (hw : Scale G W) (hc : G.coValue = 1) (hm : m ≤ 2) : Winner G := by
  obtain ⟨hx, _, ha, _⟩ := inhabited_of_perfect hc
  haveI : Nonempty A := ha
  obtain ⟨x, he⟩ := cover_fin (Fin.pos_iff_nonempty.mpr hx) hm
  have hp : 1 ≤ (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos (α := A)
  have hM : 1 ≤ 4 * (Fintype.card A : ℝ) ^ 2 * W :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hp)) hw.one
  by_contra hn
  refine (perfect_of_uniform_loss hM hc (.inr (uniform_loss hM fun H _ _ _ S => ?_))) |> hn
  let P := account S (literal G (x 0)) hw
  let Q := account S (literal G (x 1)) hw
  have hentry (a c : A) (t : ℝ) : 2 * t * bil 1 (P.row.op a S.ψ) (Q.row.op c S.ψ) ≤
      sq 1 (P.row.op a S.ψ) + sq 1 (Q.row.op c S.ψ) + t ^ 2 * (P.debit a + Q.debit c) := by
    obtain ⟨y, hy⟩ := blocked_list he (positive_total hc) hn ![a, c]
    have hb (b : B) : 2 * t * bil (S.bob y b) (P.row.op a S.ψ) (Q.row.op c S.ψ) ≤
        sq (S.bob y b) (P.row.op a S.ψ) + sq (S.bob y b) (Q.row.op c S.ψ) +
          t ^ 2 * (P.cost a y b + Q.cost c y b) := by
      have ht := S.bob_pos y b
      obtain ⟨i, hi⟩ := hy b
      fin_cases i
      · rw [bil_symm ht]
        exact (young ht _ _ t).trans (add_le_add (le_add_of_nonneg_left (sq_pos ht _))
          (mul_le_mul_of_nonneg_left ((P.amp_le (account_fails S _ hw hi)).trans
            (le_add_of_nonneg_right (Q.nn c y b))) (sq_nonneg t)))
      · exact (young ht _ _ t).trans (add_le_add (le_add_of_nonneg_right (sq_pos ht _))
          (mul_le_mul_of_nonneg_left ((Q.amp_le (account_fails S _ hw hi)).trans
            (le_add_of_nonneg_left (P.nn a y b))) (sq_nonneg t)))
    have h := sum_le_sum (s := univ) fun b _ => hb b
    simp only [sum_add_distrib, ← mul_sum, sum_bil_op, sq_sum, S.bob_sum] at h
    exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add (P.one_question a y) (Q.one_question c y)) (sq_nonneg _)))
  have hsum := sum_le_sum (s := univ) fun a _ => sum_le_sum (s := univ) fun c _ =>
    hentry a c (2 * Fintype.card A)
  have eu : ∑ a, bil 1 (P.row.op a S.ψ) S.ψ = 1 := by
    simp_rw [bil_symm positive_one _ S.ψ]; rw [bil_sum, P.row.sum_apply]; exact unit_sq S
  simp only [sum_add_distrib, ← mul_sum, bil_sum, Q.row.sum_apply, eu, sum_const, card_univ,
    nsmul_eq_mul, mul_one] at hsum
  have hP := P.row.energy S.ψ; have hQ := Q.row.energy S.ψ; rw [unit_sq S] at hP hQ
  have hPb : ∑ a, P.debit a ≤ W * (1 - G.winProb S.corr) := P.bound
  have hQb : ∑ c, Q.debit c ≤ W * (1 - G.winProb S.corr) := Q.bound
  have hm0 : 0 ≤ (Fintype.card A : ℝ) := Nat.cast_nonneg _
  have hd : 0 ≤ (Fintype.card A : ℝ) * (2 * Fintype.card A) ^ 2 := by positivity
  have hpos : 0 < (Fintype.card A : ℝ) := by positivity
  rw [mul_assoc]
  exact le_of_mul_le_mul_left (by
    linarith only [hsum, mul_le_mul_of_nonneg_left hP hm0, mul_le_mul_of_nonneg_left hQ hm0,
      mul_le_mul_of_nonneg_left hPb hd, mul_le_mul_of_nonneg_left hQb hd]) hpos

private theorem solo_winner {n : ℕ} {G : Game X Y (Fin n) B} (hw : Scale G W)
    (hc : G.coValue = 1) (hn : n ≤ 1) : Winner G := by
  have hviable (y : Y) : ∃ b, ∀ x, ∃ a, ¬ Bad G x y a b := by
    by_contra! h
    suffices G.coValue ≤ 1 - 1 / W by
      rw [hc] at this; exact (sub_lt_self _ (one_div_pos.mpr hw.pos)).not_ge this
    refine uniform_loss hw.one fun H _ _ _ S => ?_
    have hch : ∑ y', ∑ b, ∑ x, ∑ a, fee G W S.corr x a y' b ≤ W * (1 - G.winProb S.corr) := by
      refine le_trans (le_of_eq ?_) (fees_total hw S.corr_isProb)
      rw [show (∑ y', ∑ b, ∑ x, ∑ a, fee G W S.corr x a y' b) =
          ∑ y', ∑ x, ∑ a, ∑ b, fee G W S.corr x a y' b from
            sum_congr rfl fun _ _ => by rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm, sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    have hrow (b : B) : sq (S.bob y b) S.ψ ≤ ∑ x, ∑ a, fee G W S.corr x a y b := by
      obtain ⟨x, hx⟩ := h b
      have hm : ∑ a, S.corr x y a b = sq (S.bob y b) S.ψ := by
        change ∑ a, sq (S.alice x a * S.bob y b) S.ψ = _; rw [sq_sum, ← sum_mul, S.alice_sum, one_mul]
      rw [← hm]
      exact (sum_le_sum fun a _ => (hx a).cover hw S.corr_isProb).trans
        (single_le_sum (fun t _ => sum_nonneg fun a _ => fee_nonneg hw S.corr_isProb t a y b) (mem_univ x))
    have hs := sum_le_sum (s := univ) fun b _ => hrow b
    rw [sq_sum, S.bob_sum, unit_sq] at hs
    exact hs.trans ((single_le_sum (fun t _ => sum_nonneg fun b _ => sum_nonneg fun x _ =>
      sum_nonneg fun a _ => fee_nonneg hw S.corr_isProb x a t b) (mem_univ y)).trans hch)
  choose g hg using hviable
  obtain ⟨a⟩ := (inhabited_of_perfect hc).2.2.1
  refine winner_of_safe (positive_total hc) (fun _ => a) g fun x y => ?_
  obtain ⟨c, he⟩ := hg y x; rwa [show c = a by omega] at he

end GamesAndTernary

/-! ## Five binary questions: word moments, dilation, certificate soundness, and exclusion -/

namespace Five
open Kernel

abbrev J := Fin 5
abbrev Word := List J
abbrev Signs := J → Fin 2
abbrev Perm := Equiv.Perm J

private def acc {α : Type*} (p : List α) (f : α → ℝ) : ℝ := (p.map f).sum
private theorem acc_cons {α : Type*} (x : α) (l : List α) (f : α → ℝ) : acc (x :: l) f = f x + acc l f := rfl

private theorem acc_add {α : Type*} (l : List α) (f g : α → ℝ) :
    acc l (fun i => f i + g i) = acc l f + acc l g := by
  induction l with | nil => simp [acc] | cons _ _ ih => rw [acc_cons, acc_cons, acc_cons, ih]; ring

private theorem acc_finset {α β : Type*} [Fintype β] (l : List α) (f : α → β → ℝ) :
    acc l (fun i => ∑ j, f i j) = ∑ j, acc l (fun i => f i j) := by
  induction l with | nil => simp [acc] | cons _ _ ih => simp only [acc_cons, ih, sum_add_distrib]

private structure Law (m : Word → ℝ) : Prop where
  erase : ∀ (a : J) (v w : Word), m (v ++ a :: a :: w) = m (v ++ w)
  rev : ∀ w, m w.reverse = m w
  head : ∀ w, m (0 :: w) = -m w
  symm : ∀ (π : Perm), π 0 = 0 → ∀ w, m (w.map π) = m w

private structure Bounds (m : Word → ℝ) (E : ℝ) : Prop extends Law m where
  bounded : ∀ w, |m w| ≤ m []
  parity : ∀ w : Word, (∃ j : J, Odd (w.count j)) → |∑ i : J, m (w.map (Equiv.swap 0 i))| ≤ E
  gram : ∀ {α : Type} (p : List α) (w : α → Word) (c : α → ℤ),
    0 ≤ acc p fun i => acc p fun j => ((c i * c j : ℤ) : ℝ) * m ((w i).reverse ++ w j)

private structure Form (V : Type*) [AddCommGroup V] where
  b : V → V → ℝ
  symm : ∀ u v, b u v = b v u
  add : ∀ u v w, b (u + v) w = b u w + b v w
  pos : ∀ u, 0 ≤ b u u

section FormAlg
variable {V : Type*} [AddCommGroup V] (F : Form V)

private theorem Form.zero (v : V) : F.b 0 v = 0 := by have h := F.add 0 0 v; rw [zero_add] at h; linarith only [h]
private theorem Form.neg (x y : V) : F.b (-x) y = -F.b x y := by
  have h := F.add (-x) x y; rw [neg_add_cancel, F.zero] at h; linarith only [h]
private theorem Form.neg' (x y : V) : F.b x (-y) = -F.b x y := by rw [F.symm, F.neg, F.symm]
private theorem Form.add' (x y z : V) : F.b x (y + z) = F.b x y + F.b x z := by
  rw [F.symm, F.add, F.symm y, F.symm z]
private theorem Form.sub (x y z : V) : F.b (x - y) z = F.b x z - F.b y z := by
  rw [sub_eq_add_neg, F.add, F.neg, sub_eq_add_neg]
private theorem Form.sub' (x y z : V) : F.b x (y - z) = F.b x y - F.b x z := by
  rw [sub_eq_add_neg, F.add', F.neg', sub_eq_add_neg]
private theorem Form.scale (x y : V) (k : ℤ) : F.b (k • x) y = k * F.b x y :=
  (map_zsmul (⟨⟨fun u => F.b u y, F.zero y⟩, fun u v => F.add u v y⟩ : V →+ ℝ) k x).trans (zsmul_eq_mul _ _)
private theorem Form.scale' (x y : V) (k : ℤ) : F.b x (k • y) = k * F.b x y := by
  rw [F.symm, F.scale, F.symm]

private theorem Form.estimate (u v : V) (k : ℤ) : |2 * k * F.b u v| ≤ F.b u u + (k : ℝ) ^ 2 * F.b v v := by
  have h := F.pos (u - k • v); have e := F.pos (u + k • v)
  rw [F.sub, F.sub', F.sub', F.scale, F.scale, F.scale', F.scale', F.symm v u] at h
  rw [F.add, F.add', F.add', F.scale, F.scale, F.scale', F.scale', F.symm v u] at e
  exact abs_le.mpr ⟨by linarith only [e], by linarith only [h]⟩

private theorem Form.gram {α : Type*} (p : List α) (v : α → V) (c : α → ℤ) :
    0 ≤ acc p fun i => acc p fun j => ((c i * c j : ℤ) : ℝ) * F.b (v i) (v j) := by
  let a := fun i => c i • v i
  have expand (l : List α) (u : V) : F.b (l.map a).sum u = acc l (fun i => c i * F.b (v i) u) := by
    induction l with
    | nil => rw [List.map_nil, List.sum_nil, F.zero]; rfl
    | cons i l ih => rw [List.map_cons, List.sum_cons, F.add, ih, acc_cons, F.scale]
  have expand' (i : α) (l : List α) : (c i : ℝ) * F.b (v i) (l.map a).sum =
      acc l fun j => ((c i * c j : ℤ) : ℝ) * F.b (v i) (v j) := by
    induction l with
    | nil => rw [List.map_nil, List.sum_nil, F.symm, F.zero, mul_zero]; rfl
    | cons j l ih =>
      rw [List.map_cons, List.sum_cons, F.add', mul_add, ih, acc_cons, Int.cast_mul]
      simp only [a, F.scale', mul_assoc]
  have h := F.pos (p.map a).sum; rw [expand] at h; simpa only [expand'] using h

private structure Letters (V : Type*) [AddCommGroup V] where
  op : J → V → V
  inv : ∀ j u, op j (op j u) = u
  neg : ∀ j u, op j (-u) = -op j u

private def SymL (F : Form V) (X : Letters V) := ∀ j u v, F.b (X.op j u) v = F.b u (X.op j v)

private def act (X : Letters V) : Word → V → V
  | [], u => u
  | j :: w, u => X.op j (act X w u)

private theorem act_append (X : Letters V) (w z : Word) (u : V) :
    act X (w ++ z) u = act X w (act X z u) := by
  induction w with | nil => rfl | cons j w ih => rw [List.cons_append, act, act, ih]

private theorem act_neg (X : Letters V) (w : Word) (u : V) : act X w (-u) = -act X w u := by
  induction w with | nil => rfl | cons j w ih => rw [act, ih, X.neg, act]

private theorem act_inv (X : Letters V) (w : Word) (u : V) : act X w.reverse (act X w u) = u := by
  induction w with
  | nil => rfl
  | cons j w ih => rw [List.reverse_cons, act_append, act, act, act, X.inv, ih]

private theorem SymL.reverse {F : Form V} {X : Letters V} (h : SymL F X) (w : Word) (u v : V) :
    F.b (act X w u) v = F.b u (act X w.reverse v) := by
  induction w generalizing v with
  | nil => rfl
  | cons j w ih => rw [act, h j, ih, List.reverse_cons, act_append]; rfl

private theorem SymL.iso {F : Form V} {X : Letters V} (h : SymL F X) (w : Word) (u : V) :
    F.b (act X w u) (act X w u) = F.b u u := by rw [h.reverse, act_inv]

private theorem SymL.bounded {F : Form V} {X : Letters V} (h : SymL F X) (w : Word) (u : V) :
    |F.b u (act X w u)| ≤ F.b u u := by
  have e := F.estimate u (act X w u) 1
  rw [h.iso, Int.cast_one, one_pow, mul_one, one_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at e
  linarith only [e]

private theorem SymL.gram {F : Form V} {X : Letters V} (h : SymL F X) (u : V) (π : J → J)
    {α : Type*} (p : List α) (w : α → Word) (c : α → ℤ) :
    0 ≤ acc p fun i => acc p fun j => ((c i * c j : ℤ) : ℝ) * F.b u (act X (((w i).reverse ++ w j).map π) u) := by
  simpa only [h.reverse, List.map_append, List.map_reverse, act_append] using F.gram p (fun i => act X ((w i).map π) u) c

private theorem SymL.approx {F : Form V} {X : Letters V} (h : SymL F X) (w : Word) (u p : V) :
    |F.b (u - p) (act X w (u - p)) - 4 * F.b u (act X w u)| ≤
      (1 / 50000) * F.b u u + 200001 * F.b (u + p) (u + p) := by
  have fa (z x y : V) : F.b z (act X w (x + y)) = F.b z (act X w x) + F.b z (act X w y) := by
    rw [F.symm z, h.reverse, F.add, ← h.reverse, ← h.reverse, F.symm _ z, F.symm _ z]
  have fs (z x y : V) : F.b z (act X w (x - y)) = F.b z (act X w x) - F.b z (act X w y) := by
    rw [sub_eq_add_neg, fa, act_neg, F.neg', sub_eq_add_neg]
  have hdiff : F.b (u - p) (act X w (u - p)) - 4 * F.b u (act X w u) =
      F.b (u + p) (act X w (u + p)) - 2 * F.b (u + p) (act X w u) - 2 * F.b u (act X w (u + p)) := by
    simp only [F.sub, F.add, fa, fs]; ring
  rw [hdiff]
  have h₁ := F.estimate (act X w u) (u + p) 100000
  have h₂ := F.estimate u (act X w (u + p)) 100000
  rw [h.iso, F.symm _ (u + p)] at h₁; rw [h.iso] at h₂
  have e := abs_le.mp (h.bounded w (u + p))
  norm_num only [Int.cast_ofNat] at h₁ h₂
  exact abs_le.mpr ⟨by linarith only [e.1, e.2, (abs_le.mp h₁).1, (abs_le.mp h₁).2, (abs_le.mp h₂).1, (abs_le.mp h₂).2],
    by linarith only [e.1, e.2, (abs_le.mp h₁).1, (abs_le.mp h₁).2, (abs_le.mp h₂).1, (abs_le.mp h₂).2]⟩

private def toggle (i : J) (s : Signs) : Signs := fun j => if j = i then 1 - s j else s j

private def Letters.sign (X : Letters V) (s : Signs) : Letters V where
  op j u := if s j = 0 then X.op j u else -X.op j u
  inv j u := by by_cases h : s j = 0 <;> simp only [h, ite_true, ite_false, X.neg, X.inv, neg_neg]
  neg j u := by split <;> rw [X.neg]

private theorem SymL.sign {F : Form V} {X : Letters V} (h : SymL F X) (s : Signs) : SymL F (X.sign s) :=
  fun j u v => by by_cases e : s j = 0 <;> simp only [Letters.sign, e, ite_true, ite_false, F.neg, F.neg', h j]

private theorem parity_zero (X : Letters V) (u : V) (π : Perm) (w : Word) (ho : ∃ j, Odd (w.count j)) :
    ∑ s, F.b u (act (X.sign s) (w.map π) u) = 0 := by
  obtain ⟨i, hi⟩ := ho
  have hact (k : J) (s : Signs) (z : Word) :
      act (X.sign (toggle k s)) z u = if Odd (z.count k) then -act (X.sign s) z u else act (X.sign s) z u := by
    induction z with
    | nil => simp [act]
    | cons j z ih =>
      rw [act, act, ih, List.count_cons]
      by_cases e : j = k
      · subst j
        have htop (v : V) : (X.sign (toggle k s)).op k v = -(X.sign s).op k v := by
          have : s k = 0 ∨ s k = 1 := by omega
          rcases this with h | h <;> simp [Letters.sign, toggle, h]
        rw [htop]; by_cases o : Odd (z.count k) <;> simp [Nat.odd_add_one, o, (X.sign s).neg]
      · have he (v : V) : (X.sign (toggle k s)).op j v = (X.sign s).op j v := by simp [Letters.sign, toggle, e]
        rw [he]; by_cases o : Odd (z.count k) <;> simp [e, o, (X.sign s).neg]
  have hinv : Function.Involutive (toggle (π i)) := fun s => funext fun j => by
    by_cases e : j = π i <;> simp [toggle, e]
  let f (s : Signs) := F.b u (act (X.sign s) (w.map π) u)
  have hf (s : Signs) : f (toggle (π i) s) = -f s := by
    simp only [f, hact, List.count_map_of_injective _ _ π.injective, if_pos hi, F.neg']
  have he : (∑ s, f (toggle (π i) s)) = ∑ s, f s := Equiv.sum_comp (hinv.toPerm _) f
  simp only [hf, sum_neg_distrib] at he
  change ∑ s, f s = 0; linarith only [he]

private theorem perm_count : Fintype.card Perm = 120 := by rw [Fintype.card_perm, Fintype.card_fin]; decide
private theorem sign_count : Fintype.card Signs = 32 := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; decide

private def condSum (i : J) (f : Perm → ℝ) := ∑ π : Perm, if π 0 = i then f π else 0

private theorem cond_right (i : J) (f : Perm → ℝ) (ρ : Perm) (j : J) (hj : ρ j = 0) :
    condSum i (fun π => f (π * ρ)) = ∑ π : Perm, if π j = i then f π else 0 :=
  Fintype.sum_equiv (Equiv.mulRight ρ) _ _ fun π => by simp only [Equiv.coe_mulRight, Equiv.Perm.mul_apply, hj]

private theorem cond_cosets (i : J) (f : Perm → ℝ) :
    ∑ j : J, condSum i (fun π => f (π * Equiv.swap 0 j)) = ∑ π, f π := by
  simp only [cond_right i f _ _ (Equiv.swap_apply_right 0 _)]
  rw [sum_comm]; refine sum_congr rfl fun π _ => ?_
  simp only [Equiv.apply_eq_iff_eq_symm_apply, sum_ite_eq', mem_univ, ite_true]

private theorem cond_const (i : J) (c : ℝ) : condSum i (fun _ => c) = 24 * c := by
  have h := cond_cosets i (fun _ => c)
  simp only [sum_const, card_univ, perm_count, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h
  linarith only [h]

private def branch (F : Form V) (X : Letters V) (v : V) (i : J) (w : Word) : ℝ :=
  condSum i fun π => F.b v (act X (w.map π) v)

private theorem branch_law (X : Letters V) (v : V) (i : J) (hs : SymL F X) (hv : X.op i v = -v) :
    Law (branch F X v i) where
  erase a v' w := by simp only [branch, List.map_append, List.map_cons, act_append, act, X.inv]
  rev w := congrArg (condSum i) <| funext fun π => by rw [List.map_reverse, ← hs.reverse, F.symm]
  head w := by
    unfold branch condSum; rw [← sum_neg_distrib]
    refine sum_congr rfl fun π _ => ?_
    split
    · next e => dsimp only; rw [List.map_cons, act, e, ← hs i, hv, F.neg]
    · rw [neg_zero]
  symm ρ hρ w := by
    simpa only [branch, List.map_map] using cond_right i (fun π => F.b v (act X (w.map π) v)) ρ 0 hρ

end FormAlg

section KernelSoundness

private def toJ : Sym → J
  | .s0 => 0 | .s1 => 1 | .s2 => 2 | .s3 => 3 | .s4 => 4

private def toWord (w : SWord) : Word := w.map toJ

private theorem int_add (a b : ℤ) : Int.add a b = a + b := rfl
private theorem int_mul (a b : ℤ) : Int.mul a b = a * b := rfl
private theorem int_neg (a : ℤ) : Int.neg a = -a := rfl

private theorem toJ_inj {a b : Sym} (h : toJ a = toJ b) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem toJ_eq0 {a : Sym} : toJ a = 0 ↔ a = .s0 := by cases a <;> decide
private theorem beq_iff (a b : Sym) : a.beq b = true ↔ a = b := by cases a <;> cases b <;> decide
private theorem sw0_eq (b x : Sym) : toJ (Sym.sw0 b x) = Equiv.swap 0 (toJ b) (toJ x) := by
  cases b <;> cases x <;> decide

private theorem mapSw0_eq (b : Sym) (w : SWord) :
    toWord (mapSw0 b w) = (toWord w).map (Equiv.swap 0 (toJ b)) := by
  induction w with | nil => rfl | cons x w ih => simp only [mapSw0, toWord, List.map_cons, sw0_eq]; exact congrArg _ ih

private theorem revApp_eq (u v : SWord) : revApp u v = u.reverse ++ v := by
  induction u generalizing v with | nil => rfl | cons a u ih => simp [revApp, ih]

private theorem seam_len (u v : SWord) : (seam u v).length ≤ u.length + v.length := by
  induction u generalizing v with
  | nil => simp [seam, revApp_eq]
  | cons a u ih =>
    cases v with
    | nil => simp [seam, revApp_eq]
    | cons b v => simp only [seam]; split; exacts [(ih v).trans (by simp; omega), by simp [revApp_eq]; omega]

private theorem ren1_ne {a b c x : Sym} (hx : x ≠ .s0) (w : SWord) :
    ren1 a b c (x :: w) =
      if x.beq a then .s1 :: ren1 a b c w
      else if a.beq .s0 then .s1 :: ren1 x b c w
      else if x.beq b then .s2 :: ren1 a b c w
      else if b.beq .s0 then .s2 :: ren1 a x c w
      else if x.beq c then .s3 :: ren1 a b c w
      else if c.beq .s0 then .s3 :: ren1 a b x w
      else .s4 :: ren1 a b c w := by
  cases x <;> first | exact (hx rfl).elim | rfl

private theorem ren1_len (a b c : Sym) (w : SWord) : (ren1 a b c w).length = w.length := by
  induction w generalizing a b c with
  | nil => rfl
  | cons x w ih =>
    by_cases hx : x = .s0
    · subst hx; simp [ren1, ih]
    · rw [ren1_ne hx]; split_ifs <;> simp [ih]

private theorem orient_len (w : SWord) : (orient w).length = w.length := by
  unfold orient; dsimp only; split <;> try split
  all_goals simp [ren1_len, revApp_eq]

private theorem strip_len (w : SWord) (c : ℤ) : (strip w c).1.length ≤ w.length := by
  cases w with | nil => exact le_rfl | cons a w => cases a <;> simp [strip, revApp_eq]

private theorem Law.seam_eq {m : Word → ℝ} (h : Law m) (u v : SWord) :
    m (toWord (seam u v)) = m ((toWord u).reverse ++ toWord v) := by
  induction u generalizing v with
  | nil => simp [seam, revApp_eq, toWord]
  | cons a u ih =>
    cases v with
    | nil => simp [seam, revApp_eq, toWord]
    | cons b v =>
      simp only [seam]
      by_cases hab : a.beq b
      · rw [if_pos hab, ih v]; obtain rfl := (beq_iff a b).mp hab
        simpa [toWord, List.append_assoc] using (h.erase (toJ a) (toWord u).reverse (toWord v)).symm
      · rw [if_neg hab, revApp_eq]; simp [toWord, List.append_assoc]

private def mkPerm (a b c : Sym) : Perm :=
  let p1 : Perm := if a = .s0 then 1 else Equiv.swap 1 (toJ a)
  let p2 : Perm := if b = .s0 then p1 else Equiv.swap 2 (p1 (toJ b)) * p1
  if c = .s0 then p2 else Equiv.swap 3 (p2 (toJ c)) * p2

private theorem mkPerm_spec (a b c : Sym)
    (hab : a = .s0 → b = .s0) (hbc : b = .s0 → c = .s0)
    (h1 : a ≠ .s0 → b ≠ a) (h2 : a ≠ .s0 → c ≠ a) (h3 : b ≠ .s0 → c ≠ b) :
    mkPerm a b c 0 = 0 ∧ (a ≠ .s0 → mkPerm a b c (toJ a) = 1) ∧
    (b ≠ .s0 → mkPerm a b c (toJ b) = 2) ∧ (c ≠ .s0 → mkPerm a b c (toJ c) = 3) := by
  unfold mkPerm; dsimp only
  let p1 : Perm := if a = .s0 then 1 else Equiv.swap 1 (toJ a)
  let p2 : Perm := if b = .s0 then p1 else Equiv.swap 2 (p1 (toJ b)) * p1
  have hp10 : p1 0 = 0 := by
    by_cases ha : a = .s0
    · simp [p1, ha]
    · simp only [p1, if_neg ha]; exact Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm (mt toJ_eq0.mp ha))
  have hp1a (ha : a ≠ .s0) : p1 (toJ a) = 1 := by simp [p1, ha]
  have hp20 : p2 0 = 0 := by
    by_cases hb : b = .s0
    · simp [p2, hb, hp10]
    · simp only [p2, if_neg hb, Equiv.Perm.mul_apply, hp10]
      exact Equiv.swap_apply_of_ne_of_ne (by decide) (fun e => hb (toJ_eq0.mp (p1.injective (hp10.trans e)).symm))
  have hp2a (ha : a ≠ .s0) : p2 (toJ a) = 1 := by
    by_cases hb : b = .s0
    · simp [p2, hb, hp1a ha]
    · simp only [p2, if_neg hb, Equiv.Perm.mul_apply, hp1a ha]
      exact Equiv.swap_apply_of_ne_of_ne (by decide) (fun e => h1 ha (toJ_inj (p1.injective ((hp1a ha).trans e)).symm))
  have hp2b (hb : b ≠ .s0) : p2 (toJ b) = 2 := by simp [p2, hb]
  by_cases hc : c = .s0
  · simp only [if_pos hc]; exact ⟨hp20, hp2a, hp2b, fun h => (h hc).elim⟩
  · simp only [if_neg hc, Equiv.Perm.mul_apply]
    have hb : b ≠ .s0 := mt hbc hc; have ha : a ≠ .s0 := mt hab hb
    refine ⟨?_, fun _ => ?_, fun _ => ?_, fun _ => Equiv.swap_apply_right _ _⟩
    · rw [hp20]; exact Equiv.swap_apply_of_ne_of_ne (by decide) (fun e => hc (toJ_eq0.mp (p2.injective (hp20.trans e)).symm))
    · rw [hp2a ha]; exact Equiv.swap_apply_of_ne_of_ne (by decide) (fun e => h2 ha (toJ_inj (p2.injective ((hp2a ha).trans e)).symm))
    · rw [hp2b hb]; exact Equiv.swap_apply_of_ne_of_ne (by decide) (fun e => h3 hb (toJ_inj (p2.injective ((hp2b hb).trans e)).symm))

private theorem ren1_perm (a b c : Sym)
    (hab : a = .s0 → b = .s0) (hbc : b = .s0 → c = .s0)
    (h1 : a ≠ .s0 → b ≠ a) (h2 : a ≠ .s0 → c ≠ a) (h3 : b ≠ .s0 → c ≠ b) (w : SWord) :
    ∃ π : Perm, π 0 = 0 ∧ (a ≠ .s0 → π (toJ a) = 1) ∧ (b ≠ .s0 → π (toJ b) = 2) ∧
      (c ≠ .s0 → π (toJ c) = 3) ∧ toWord (ren1 a b c w) = (toWord w).map π := by
  induction w generalizing a b c with
  | nil => obtain ⟨p0, p1, p2, p3⟩ := mkPerm_spec a b c hab hbc h1 h2 h3; exact ⟨mkPerm a b c, p0, p1, p2, p3, rfl⟩
  | cons x w ih =>
    by_cases hx0 : x = .s0
    · subst hx0; obtain ⟨π, h0, ha, hb, hc, hw⟩ := ih a b c hab hbc h1 h2 h3
      exact ⟨π, h0, ha, hb, hc, by simp only [ren1, toWord, List.map_cons, toJ, h0]; exact congrArg _ hw⟩
    · rw [ren1_ne hx0]
      split_ifs with hxa ha0 hxb hb0 hxc hc0
      · obtain rfl := (beq_iff x a).mp hxa
        obtain ⟨π, h0, ha, hb, hc, hw⟩ := ih x b c hab hbc h1 h2 h3
        exact ⟨π, h0, ha, hb, hc, by simp only [toWord, List.map_cons, ha hx0]; exact congrArg (1 :: ·) hw⟩
      · obtain rfl := (beq_iff a .s0).mp ha0
        have hb0 := hab rfl; subst hb0; have hc0 := hbc rfl; subst hc0
        obtain ⟨π, h0, hx1, _, _, hw⟩ := ih x .s0 .s0 (fun h => (hx0 h).elim) (fun _ => rfl)
          (fun _ => Ne.symm hx0) (fun _ => Ne.symm hx0) (fun h => (h rfl).elim)
        exact ⟨π, h0, fun h => (h rfl).elim, fun h => (h rfl).elim, fun h => (h rfl).elim,
          by simp only [toWord, List.map_cons, hx1 hx0]; exact congrArg (1 :: ·) hw⟩
      · obtain rfl := (beq_iff x b).mp hxb
        obtain ⟨π, h0, ha, hb, hc, hw⟩ := ih a x c hab hbc h1 h2 h3
        exact ⟨π, h0, ha, hb, hc, by simp only [toWord, List.map_cons, hb hx0]; exact congrArg (2 :: ·) hw⟩
      · obtain rfl := (beq_iff b .s0).mp hb0
        have hc0 := hbc rfl; subst hc0
        have ha0' : a ≠ .s0 := fun e => ha0 ((beq_iff a .s0).mpr e)
        have hxa' : x ≠ a := fun e => hxa ((beq_iff x a).mpr e)
        obtain ⟨π, h0, ha, hx2, _, hw⟩ := ih a x .s0 (fun h => (ha0' h).elim) (fun h => (hx0 h).elim)
          (fun _ => hxa') (fun _ e => ha0' e.symm) (fun _ => Ne.symm hx0)
        exact ⟨π, h0, ha, fun h => (h rfl).elim, fun h => (h rfl).elim,
          by simp only [toWord, List.map_cons, hx2 hx0]; exact congrArg (2 :: ·) hw⟩
      · obtain rfl := (beq_iff x c).mp hxc
        obtain ⟨π, h0, ha, hb, hc, hw⟩ := ih a b x hab hbc h1 h2 h3
        exact ⟨π, h0, ha, hb, hc, by simp only [toWord, List.map_cons, hc hx0]; exact congrArg (3 :: ·) hw⟩
      · obtain rfl := (beq_iff c .s0).mp hc0
        have ha0' : a ≠ .s0 := fun e => ha0 ((beq_iff a .s0).mpr e)
        have hb0' : b ≠ .s0 := fun e => hb0 ((beq_iff b .s0).mpr e)
        obtain ⟨π, h0, ha, hb, hx3, hw⟩ := ih a b x (fun h => (ha0' h).elim) (fun h => (hb0' h).elim)
          h1 (fun _ e => hxa ((beq_iff x a).mpr e)) (fun _ e => hxb ((beq_iff x b).mpr e))
        exact ⟨π, h0, ha, hb, fun h => (h rfl).elim,
          by simp only [toWord, List.map_cons, hx3 hx0]; exact congrArg (3 :: ·) hw⟩
      · obtain ⟨π, h0, ha, hb, hc, hw⟩ := ih a b c hab hbc h1 h2 h3
        have hne (y : Sym) (hy : x ≠ y) (k : J) (hk : π (toJ y) = k) : (π (toJ x)).val ≠ k.val :=
          fun e => hy (toJ_inj (π.injective (Fin.ext (e.trans (congrArg Fin.val hk.symm)))))
        have h4 : π (toJ x) = 4 := Fin.ext (by
          have := (π (toJ x)).isLt
          have := hne .s0 hx0 0 h0
          have := hne a (fun e => hxa ((beq_iff x a).mpr e)) 1 (ha fun e => ha0 ((beq_iff a .s0).mpr e))
          have := hne b (fun e => hxb ((beq_iff x b).mpr e)) 2 (hb fun e => hb0 ((beq_iff b .s0).mpr e))
          have := hne c (fun e => hxc ((beq_iff x c).mpr e)) 3 (hc fun e => hc0 ((beq_iff c .s0).mpr e))
          omega)
        exact ⟨π, h0, ha, hb, hc, by simp only [toWord, List.map_cons, h4]; exact congrArg (4 :: ·) hw⟩

private theorem Law.orient_eq {m : Word → ℝ} (h : Law m) (w : SWord) :
    m (toWord (orient w)) = m (toWord w) := by
  have hren (u : SWord) : m (toWord (ren1 .s0 .s0 .s0 u)) = m (toWord u) := by
    obtain ⟨π, h0, _, _, _, hw⟩ := ren1_perm .s0 .s0 .s0 (fun _ => rfl) (fun _ => rfl)
      (fun h => (h rfl).elim) (fun h => (h rfl).elim) (fun h => (h rfl).elim) u
    rw [hw, h.symm π h0]
  have hr (u : SWord) : m (toWord (ren1 .s0 .s0 .s0 (revApp u []))) = m (toWord u) := by
    rw [hren, revApp_eq, List.append_nil]; simpa [toWord] using h.rev (toWord u)
  unfold orient; dsimp only; split <;> try split
  all_goals first | exact hren _ | exact hr _

private theorem Law.strip_eq {m : Word → ℝ} (h : Law m) (w : SWord) (c : ℤ) :
    ((strip w c).2 : ℝ) * m (toWord (strip w c).1) = (c : ℝ) * m (toWord w) := by
  cases w with
  | nil => rfl
  | cons a w =>
    cases a <;> simp only [strip, revApp_eq, List.append_nil, toWord, List.map_reverse, List.map_cons, toJ, int_neg]
    · rw [Int.cast_neg, h.rev, h.head]; ring
    all_goals rw [← List.reverse_cons, List.map_reverse, h.rev]; simp [toJ]

private def evalTable : Table → (SWord → ℝ) → ℝ
  | .empty, _ => 0
  | .node k a b c d e, f =>
    (k : ℝ) * f [] + evalTable a (fun w => f (.s0 :: w)) + evalTable b (fun w => f (.s1 :: w)) +
      evalTable c (fun w => f (.s2 :: w)) + evalTable d (fun w => f (.s3 :: w)) +
      evalTable e (fun w => f (.s4 :: w))

private theorem evalTable_mono (w : SWord) (k : ℤ) (f : SWord → ℝ) :
    evalTable (Table.mono w k) f = (k : ℝ) * f w := by
  induction w generalizing f with
  | nil => simp [Table.mono, evalTable]
  | cons s w ih => cases s <;> simp [Table.mono, evalTable, ih]

private theorem evalTable_plus (p q : Table) (f : SWord → ℝ) :
    evalTable (Table.plus p q) f = evalTable p f + evalTable q f := by
  induction p generalizing q f with
  | empty => simp [Table.plus, evalTable]
  | node k a b c d e ha hb hc hd he =>
    cases q with
    | empty => simp [Table.plus, evalTable]
    | node l p1 p2 p3 p4 p5 =>
      rw [Table.plus, evalTable, ha, hb, hc, hd, he, evalTable, evalTable, int_add, Int.cast_add]; ring

private theorem mergePairs_len (xs : List Table) : (Table.mergePairs xs).length ≤ (xs.length + 1) / 2 := by
  match xs with
  | [] | [_] => simp [Table.mergePairs]
  | _ :: _ :: rest => simp only [Table.mergePairs, List.length_cons]; have := mergePairs_len rest; omega

private theorem evalTable_mergePairs (xs : List Table) (f : SWord → ℝ) :
    ((Table.mergePairs xs).map fun t => evalTable t f).sum = (xs.map fun t => evalTable t f).sum := by
  match xs with
  | [] | [_] => rfl
  | x :: y :: rest =>
    simp only [Table.mergePairs, List.map_cons, List.sum_cons, evalTable_plus, evalTable_mergePairs rest, add_assoc]

private theorem evalTable_mergeAll (fuel : ℕ) (xs : List Table) (h : xs.length ≤ 2 ^ fuel) (f : SWord → ℝ) :
    evalTable (Table.mergeAll fuel xs) f = (xs.map fun t => evalTable t f).sum := by
  induction fuel generalizing xs with
  | zero => match xs with | [] => rfl | [x] => simp [Table.mergeAll] | _ :: _ :: _ => simp at h
  | succ fuel ih =>
    match xs with
    | [] => rfl
    | [x] => simp [Table.mergeAll]
    | x :: y :: rest =>
      have hm := mergePairs_len (x :: y :: rest); simp only [List.length_cons, pow_succ] at h hm
      simp only [Table.mergeAll]; rw [ih _ (by omega), evalTable_mergePairs]

private theorem evalTable_rawTerm {m : Word → ℝ} (h : Law m) (w : SWord) (k : ℤ) :
    evalTable (Table.rawTerm w k) (fun u => m (toWord u)) = (k : ℝ) * m (toWord w) := by
  unfold Table.rawTerm; dsimp only; rw [evalTable_mono, h.strip_eq, h.strip_eq]

private theorem evalTable_normTree {m : Word → ℝ} (h : Law m) (pre : SWord) (t : Table) :
    evalTable (Table.normTree pre t) (fun u => m (toWord u)) =
      evalTable t (fun u => m (toWord (revApp u pre))) := by
  induction t generalizing pre with
  | empty => rfl
  | node k a b c d e ha hb hc hd he =>
    have hpre (s : Sym) : (fun u => m (toWord (revApp u (s :: pre)))) =
        (fun u => m (toWord (revApp (s :: u) pre))) := rfl
    have hstep (t0 : Table) (ht0 : evalTable t0 (fun u => m (toWord u)) = (k : ℝ) * m (toWord pre)) :
        evalTable (Table.plus (Table.plus (Table.plus t0 (Table.normTree (.s0 :: pre) a))
          (Table.plus (Table.normTree (.s1 :: pre) b) (Table.normTree (.s2 :: pre) c)))
          (Table.plus (Table.normTree (.s3 :: pre) d) (Table.normTree (.s4 :: pre) e)))
          (fun u => m (toWord u)) =
          evalTable (.node k a b c d e) (fun u => m (toWord (revApp u pre))) := by
      simp only [evalTable_plus, ht0, ha, hb, hc, hd, he, evalTable, hpre]
      change _ = (k : ℝ) * m (toWord pre) + _ + _ + _ + _ + _; ring
    cases k with
    | ofNat n => cases n with
      | zero => exact hstep .empty (by simp [evalTable])
      | succ n => simp only [Table.normTree]; exact hstep _ (by rw [evalTable_mono, h.orient_eq])
    | negSucc n => simp only [Table.normTree]; exact hstep _ (by rw [evalTable_mono, h.orient_eq])

private theorem natAbs_cast_eq_abs (k : ℤ) : ((Int.ofNat (Int.natAbs k) : ℤ) : ℝ) = |(k : ℝ)| := by
  rw [Int.ofNat_eq_natCast, Int.cast_natCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

private theorem evalTable_mass (t : Table) (f : SWord → ℝ) (M : ℝ) (h : ∀ w, |f w| ≤ M) :
    evalTable t f ≤ (Table.mass t : ℝ) * M := by
  induction t generalizing f with
  | empty => simp [evalTable, Table.mass]
  | node k a b c d e ha hb hc hd he =>
    rw [evalTable, Table.mass]; simp only [int_add, Int.cast_add, add_mul, natAbs_cast_eq_abs]
    have hh := ((le_abs_self ((k : ℝ) * f [])).trans_eq (abs_mul _ _)).trans
      (mul_le_mul_of_nonneg_left (h []) (abs_nonneg _))
    linarith only [hh, ha (fun w => f (.s0 :: w)) (fun _ => h _), hb (fun w => f (.s1 :: w)) (fun _ => h _),
      hc (fun w => f (.s2 :: w)) (fun _ => h _), hd (fun w => f (.s3 :: w)) (fun _ => h _),
      he (fun w => f (.s4 :: w)) (fun _ => h _)]

private theorem evalTable_cap (t : Table) (f : SWord → ℝ) (h : ∀ w, |f w| ≤ f []) :
    evalTable t f ≤ (Table.cap t : ℝ) * f [] := by
  cases t with
  | empty => simp [evalTable, Table.cap]
  | node k a b c d e =>
    rw [evalTable, Table.cap]; simp only [int_add, Int.cast_add, add_mul]
    linarith only [evalTable_mass a (fun w => f (.s0 :: w)) _ (fun _ => h _),
      evalTable_mass b (fun w => f (.s1 :: w)) _ (fun _ => h _),
      evalTable_mass c (fun w => f (.s2 :: w)) _ (fun _ => h _),
      evalTable_mass d (fun w => f (.s3 :: w)) _ (fun _ => h _),
      evalTable_mass e (fun w => f (.s4 :: w)) _ (fun _ => h _)]

private def depth : Table → ℕ
  | .empty => 0
  | .node _ a b c d e => 1 + max (depth a) (max (depth b) (max (depth c) (max (depth d) (depth e))))

private theorem depth_mono (w : SWord) (k : ℤ) : depth (Table.mono w k) ≤ w.length + 1 := by
  induction w with | nil => simp [Table.mono, depth] | cons s w ih => cases s <;> simp [Table.mono, depth] <;> omega

private theorem max5_of {a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 c1 c2 c3 c4 c5 : ℕ}
    (h1 : c1 ≤ max a1 b1) (h2 : c2 ≤ max a2 b2) (h3 : c3 ≤ max a3 b3)
    (h4 : c4 ≤ max a4 b4) (h5 : c5 ≤ max a5 b5) :
    max c1 (max c2 (max c3 (max c4 c5))) ≤
      max (max a1 (max a2 (max a3 (max a4 a5)))) (max b1 (max b2 (max b3 (max b4 b5)))) := by
  have m (x y u v : ℕ) (hx : x ≤ u) (hy : y ≤ v) : max x y ≤ max u v := max_le_max hx hy
  exact max_le (h1.trans (m _ _ _ _ (le_max_left _ _) (le_max_left _ _)))
    (max_le (h2.trans (m _ _ _ _ ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_left _ _).trans (le_max_right _ _))))
      (max_le (h3.trans (m _ _ _ _ ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
        (max_le (h4.trans (m _ _ _ _ ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
          ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))))
          (h5.trans (m _ _ _ _ ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
            ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))))))

private theorem depth_plus (p q : Table) : depth (Table.plus p q) ≤ max (depth p) (depth q) := by
  induction p generalizing q with
  | empty => simp [Table.plus, depth]
  | node k a b c d e ha hb hc hd he =>
    cases q with
    | empty => simp [Table.plus, depth]
    | node l p1 p2 p3 p4 p5 =>
      simp only [Table.plus, depth]
      exact (Nat.add_le_add_left (max5_of (ha p1) (hb p2) (hc p3) (hd p4) (he p5)) 1).trans_eq
        (Nat.add_max_add_left 1 _ _).symm

private theorem depth_mergePairs (xs : List Table) (d : ℕ) (h : ∀ t ∈ xs, depth t ≤ d) :
    ∀ t ∈ Table.mergePairs xs, depth t ≤ d := by
  match xs with
  | [] => intro _ ht; cases ht
  | [_] => exact h
  | x :: y :: rest =>
    intro t ht; simp only [Table.mergePairs, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact (depth_plus x y).trans (max_le (h x (by simp)) (h y (by simp)))
    · exact depth_mergePairs rest d (fun u hu => h u (by simp [hu])) t ht

private theorem depth_mergeAll (fuel : ℕ) (xs : List Table) (d : ℕ) (h : ∀ t ∈ xs, depth t ≤ d) :
    depth (Table.mergeAll fuel xs) ≤ d := by
  induction fuel generalizing xs with
  | zero => match xs with | [] | _ :: _ :: _ => simp [Table.mergeAll, depth] | [x] => exact h x (by simp)
  | succ fuel ih => match xs with | [] => simp [Table.mergeAll, depth] | [x] => exact h x (by simp) | _ :: _ :: _ => exact ih _ (depth_mergePairs _ d h)

private theorem le_max5 {a1 a2 a3 a4 a5 n : ℕ}
    (h : max a1 (max a2 (max a3 (max a4 a5))) ≤ n) : a1 ≤ n ∧ a2 ≤ n ∧ a3 ≤ n ∧ a4 ≤ n ∧ a5 ≤ n := by
  rw [max_le_iff, max_le_iff, max_le_iff, max_le_iff] at h; exact h

private theorem depth_normTree (pre : SWord) (t : Table) (d : ℕ)
    (h : pre.length + depth t ≤ d + 1) : depth (Table.normTree pre t) ≤ d + 1 := by
  induction t generalizing pre with
  | empty => simp [Table.normTree, depth]
  | node k a b c d' e ha hb hc hd he =>
    simp only [depth] at h
    have hpre_le : pre.length ≤ d := Nat.le_of_succ_le_succ ((Nat.add_le_add_left (Nat.le_add_right 1 _) _).trans h)
    obtain ⟨m1, m2, m3, m4, m5⟩ := le_max5 (Nat.le_sub_of_add_le' (Nat.le_of_succ_le_succ
      (by simpa only [Nat.add_assoc, Nat.add_comm 1] using h)))
    have h1 := ha (.s0 :: pre) (by simp; omega); have h2 := hb (.s1 :: pre) (by simp; omega)
    have h3 := hc (.s2 :: pre) (by simp; omega); have h4 := hd (.s3 :: pre) (by simp; omega)
    have h5 := he (.s4 :: pre) (by simp; omega)
    have hstep (t0 : Table) (ht0 : depth t0 ≤ d + 1) :
        depth (Table.plus (Table.plus (Table.plus t0 (Table.normTree (.s0 :: pre) a))
          (Table.plus (Table.normTree (.s1 :: pre) b) (Table.normTree (.s2 :: pre) c)))
          (Table.plus (Table.normTree (.s3 :: pre) d') (Table.normTree (.s4 :: pre) e))) ≤ d + 1 :=
      (depth_plus _ _).trans (max_le ((depth_plus _ _).trans (max_le
        ((depth_plus _ _).trans (max_le ht0 h1)) ((depth_plus _ _).trans (max_le h2 h3))))
        ((depth_plus _ _).trans (max_le h4 h5)))
    cases k with
    | ofNat n => cases n with
      | zero => exact hstep .empty (by simp [depth])
      | succ n => exact hstep _ ((depth_mono _ _).trans (by rw [orient_len]; omega))
    | negSucc n => exact hstep _ ((depth_mono _ _).trans (by rw [orient_len]; omega))

private def symCode : Sym → ℕ
  | .s0 => 1 | .s1 => 2 | .s2 => 3 | .s3 => 4 | .s4 => 5

private def encS : SWord → ℕ
  | [] => 0
  | s :: w => symCode s + 6 * encS w

private theorem decodeGo_encS (fuel : ℕ) (w : SWord) (h : w.length ≤ fuel) :
    decodeGo fuel (encS w) = w := by
  induction fuel generalizing w with
  | zero => cases w <;> simp_all [decodeGo]
  | succ fuel ih =>
    cases w with
    | nil => rfl
    | cons s w =>
      simp only [List.length_cons] at h
      have hpos : encS (s :: w) ≠ 0 := by cases s <;> simp [encS, symCode]
      have hmod : encS (s :: w) % 6 = symCode s := by cases s <;> simp [encS, symCode, Nat.add_mul_mod_self_left]
      have hdiv : encS (s :: w) / 6 = encS w := by cases s <;> simp [encS, symCode, Nat.add_mul_div_left]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos
      rw [hk]; simp only [decodeGo]; rw [← hk, hmod, hdiv, ih w (by omega)]; cases s <;> rfl

private theorem encS_append (w : SWord) (s : Sym) :
    encS (w ++ [s]) = encS w + symCode s * 6 ^ w.length := by
  induction w with | nil => simp [encS] | cons a w ih => simp [encS, ih, pow_succ]; ring

private def evalKV (xs : List (ℕ × ℤ)) (f : SWord → ℝ) : ℝ :=
  (xs.map fun p => (p.2 : ℝ) * f (decode p.1)).sum

private theorem evalKV_toKVGo (t : Table) (w : SWord) (acc : List (ℕ × ℤ))
    (hd : w.length + depth t ≤ 9) (f : SWord → ℝ) :
    evalKV (Table.toKVGo (encS w) (6 ^ w.length) t acc) f =
      evalTable t (fun u => f (w ++ u)) + evalKV acc f := by
  induction t generalizing w acc with
  | empty => simp [Table.toKVGo, evalTable]
  | node k a b c d e ha hb hc hd' he =>
    simp only [depth] at hd
    have hw_le : w.length ≤ 8 := Nat.le_of_succ_le_succ ((Nat.add_le_add_left (Nat.le_add_right 1 _) _).trans hd)
    obtain ⟨m1, m2, m3, m4, m5⟩ := le_max5 (Nat.le_sub_of_add_le' (Nat.le_of_succ_le_succ
      (by simpa only [Nat.add_assoc, Nat.add_comm 1] using hd)))
    have hstep (s : Sym) : Nat.add (encS w) (Nat.mul (symCode s) (6 ^ w.length)) = encS (w ++ [s]) := by simp [encS_append]
    have hpow (s : Sym) : Nat.mul (6 ^ w.length) 6 = 6 ^ (w ++ [s]).length := by simp [pow_succ]
    have hrest (rest : List (ℕ × ℤ)) :
        evalKV (Table.toKVGo (Nat.add (encS w) (6 ^ w.length)) (Nat.mul (6 ^ w.length) 6) a
          (Table.toKVGo (Nat.add (encS w) (Nat.mul 2 (6 ^ w.length))) (Nat.mul (6 ^ w.length) 6) b
            (Table.toKVGo (Nat.add (encS w) (Nat.mul 3 (6 ^ w.length))) (Nat.mul (6 ^ w.length) 6) c
              (Table.toKVGo (Nat.add (encS w) (Nat.mul 4 (6 ^ w.length))) (Nat.mul (6 ^ w.length) 6) d
                (Table.toKVGo (Nat.add (encS w) (Nat.mul 5 (6 ^ w.length))) (Nat.mul (6 ^ w.length) 6) e rest))))) f =
          evalTable a (fun u => f (w ++ .s0 :: u)) + evalTable b (fun u => f (w ++ .s1 :: u)) +
          evalTable c (fun u => f (w ++ .s2 :: u)) + evalTable d (fun u => f (w ++ .s3 :: u)) +
          evalTable e (fun u => f (w ++ .s4 :: u)) + evalKV rest f := by
      rw [show Nat.add (encS w) (6 ^ w.length) = encS (w ++ [Sym.s0]) by simpa [symCode] using hstep .s0,
        show Nat.add (encS w) (Nat.mul 2 (6 ^ w.length)) = encS (w ++ [Sym.s1]) from hstep .s1,
        show Nat.add (encS w) (Nat.mul 3 (6 ^ w.length)) = encS (w ++ [Sym.s2]) from hstep .s2,
        show Nat.add (encS w) (Nat.mul 4 (6 ^ w.length)) = encS (w ++ [Sym.s3]) from hstep .s3,
        show Nat.add (encS w) (Nat.mul 5 (6 ^ w.length)) = encS (w ++ [Sym.s4]) from hstep .s4,
        show Nat.mul (6 ^ w.length) 6 = 6 ^ (w ++ [Sym.s0]).length from hpow .s0,
        ha (w ++ [Sym.s0]) _ (by simp; omega),
        show (w ++ [Sym.s0]).length = (w ++ [Sym.s1]).length by simp, hb (w ++ [Sym.s1]) _ (by simp; omega),
        show (w ++ [Sym.s1]).length = (w ++ [Sym.s2]).length by simp, hc (w ++ [Sym.s2]) _ (by simp; omega),
        show (w ++ [Sym.s2]).length = (w ++ [Sym.s3]).length by simp, hd' (w ++ [Sym.s3]) _ (by simp; omega),
        show (w ++ [Sym.s3]).length = (w ++ [Sym.s4]).length by simp, he (w ++ [Sym.s4]) rest (by simp; omega)]
      simp only [List.append_assoc, List.singleton_append]; ring
    have hdec : decode (encS w) = w := decodeGo_encS 8 w (by omega)
    cases k with
    | ofNat n => cases n with
      | zero => simp only [Table.toKVGo, evalTable, Int.ofNat_eq_natCast, Nat.cast_zero, Int.cast_zero, zero_mul, zero_add]; exact hrest acc
      | succ n =>
        simp only [Table.toKVGo, evalTable, List.append_nil]
        change ((Int.ofNat n.succ : ℤ) : ℝ) * f (decode (encS w)) + evalKV _ f = _
        rw [hdec, hrest]; abel
    | negSucc n =>
      simp only [Table.toKVGo, evalTable, List.append_nil]
      change ((Int.negSucc n : ℤ) : ℝ) * f (decode (encS w)) + evalKV _ f = _
      rw [hdec, hrest]; abel

private theorem eqKV_eq {xs ys : List (ℕ × ℤ)} (h : eqKV xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [eqKV]
  | cons x xs ih =>
    cases ys with
    | nil => simp [eqKV] at h
    | cons y ys =>
      simp only [eqKV, Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq] at h
      exact congrArg₂ List.cons (Prod.ext h.1.1 h.1.2) (ih h.2)

private theorem triRange_append_drop (k : ℕ) (xs : List DCol) :
    triRange k xs ++ triTables (xs.drop k) = triTables xs := by
  induction k generalizing xs with
  | zero => simp [triRange]
  | succ k ih => cases xs with | nil => rfl | cons u us => simp [triRange, triTables, ih]

private theorem triRange_len (k : ℕ) (xs : List DCol) : (triRange k xs).length ≤ k := by
  induction k generalizing xs with | zero => simp [triRange] | succ k ih => cases xs <;> simp [triRange]; exact ih _

private theorem triTables_len (xs : List DCol) : (triTables xs).length = xs.length := by
  induction xs with | nil => rfl | cons _ _ ih => simp [triTables, ih]

private theorem rowList_len (u : DCol) (vs : List DCol) : (rowList u vs).length = vs.length := by
  induction vs with | nil => rfl | cons _ _ ih => simp [rowList, ih]

private theorem relTables_len (rg : List (List ℕ × ℤ)) : (relTables rg).length = rg.length := by
  induction rg with | nil => rfl | cons _ _ ih => simp [relTables, ih]

private theorem eval_rowList {m : Word → ℝ} (h : Law m) (u : DCol) (vs : List DCol) :
    ((rowList u vs).map fun t => evalTable t (fun w => m (toWord w))).sum =
      acc vs fun v => (2 * dot u v : ℝ) * m ((toWord u.w).reverse ++ toWord v.w) := by
  induction vs with
  | nil => rfl
  | cons v vs ih => rw [rowList, List.map_cons, List.sum_cons, ih, acc_cons, evalTable_rawTerm h, h.seam_eq]; simp

private theorem eval_triTables {m : Word → ℝ} (h : Law m) (xs : List DCol) (hlen : xs.length ≤ 128) :
    ((triTables xs).map fun t => evalTable t (fun w => m (toWord w))).sum =
      acc xs fun u => acc xs fun v => (dot u v : ℝ) * m ((toWord u.w).reverse ++ toWord v.w) := by
  induction xs with
  | nil => rfl
  | cons u us ih =>
    have hsym (v : DCol) : (dot v u : ℝ) * m ((toWord v.w).reverse ++ toWord u.w) =
        (dot u v : ℝ) * m ((toWord u.w).reverse ++ toWord v.w) := by
      have hd : dot v u = dot u v := by simp only [dot, int_add, int_mul]; ring
      rw [hd, ← h.rev ((toWord v.w).reverse ++ toWord u.w), List.reverse_append, List.reverse_reverse]
    rw [triTables, List.map_cons, List.sum_cons, evalTable_mergeAll 8 _ (by simp [rowList_len] at hlen ⊢; omega),
      List.map_cons, List.sum_cons, evalTable_rawTerm h, h.seam_eq, eval_rowList h,
      ih (by simp at hlen; omega), acc_cons, acc_cons]
    have hacc : acc us (fun v => acc (u :: us) fun w => (dot v w : ℝ) * m ((toWord v.w).reverse ++ toWord w.w)) =
        acc us (fun v => (dot u v : ℝ) * m ((toWord u.w).reverse ++ toWord v.w)) +
        acc us (fun v => acc us fun w => (dot v w : ℝ) * m ((toWord v.w).reverse ++ toWord w.w)) := by
      simp_rw [acc_cons, hsym]; exact acc_add us _ _
    have h2 : acc us (fun v => (2 * dot u v : ℝ) * m ((toWord u.w).reverse ++ toWord v.w)) =
        acc us (fun v => (dot u v : ℝ) * m ((toWord u.w).reverse ++ toWord v.w)) +
        acc us (fun v => (dot u v : ℝ) * m ((toWord u.w).reverse ++ toWord v.w)) := by
      rw [← acc_add]; congr 1; funext v; ring
    rw [hacc, h2]; ring

private theorem countSym_eq (s : Sym) (w : SWord) : countSym s w = (toWord w).count (toJ s) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    simp only [countSym, toWord, List.map_cons, List.count_cons, ih]
    by_cases h : x.beq s
    · rw [if_pos h, (beq_iff x s).mp h]; simp
    · rw [if_neg h]; have hn : toJ x ≠ toJ s := fun e => h ((beq_iff x s).mpr (toJ_inj e)); simp [hn]

private theorem Bounds.subTable_ge {m : Word → ℝ} {E : ℝ} (h : Bounds m E) (w : SWord) (k : ℤ)
    (ho : oddSWord w = true) : -(|(k : ℝ)|) * E ≤ evalTable (subTable w k) (fun u => m (toWord u)) := by
  have hodd : ∃ i : J, Odd ((toWord w).count i) := by
    simp only [oddSWord, Bool.or_eq_true, beq_iff_eq, countSym_eq] at ho
    rcases ho with (((h | h) | h) | h) | h
    · exact ⟨0, Nat.odd_iff.mpr h⟩
    · exact ⟨1, Nat.odd_iff.mpr h⟩
    · exact ⟨2, Nat.odd_iff.mpr h⟩
    · exact ⟨3, Nat.odd_iff.mpr h⟩
    · exact ⟨4, Nat.odd_iff.mpr h⟩
  have hu := (le_abs_self ((k : ℝ) * ∑ i : J, m ((toWord w).map (Equiv.swap 0 i)))).trans
    ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left (h.parity (toWord w) hodd) (abs_nonneg _)))
  rw [Fin.sum_univ_five] at hu
  have h0 : (toWord w).map (Equiv.swap 0 0) = toWord w := by simp
  simp only [subTable, evalTable_plus, evalTable_rawTerm h.toLaw, mapSw0_eq, toJ, int_neg, Int.cast_neg]
  rw [h0] at hu; linarith only [hu]

private theorem depth_triTables_le (xs : List DCol) (h : ∀ c ∈ xs, c.w.length ≤ 4) :
    ∀ t ∈ triTables xs, depth t ≤ 9 := by
  have hraw (w : SWord) (k : ℤ) (hw : w.length ≤ 8) : depth (Table.rawTerm w k) ≤ 9 := by
    unfold Table.rawTerm; dsimp only
    have := strip_len w k; have := strip_len (strip w k).1 (strip w k).2
    exact (depth_mono _ _).trans (by omega)
  induction xs with
  | nil => intro _ ht; cases ht
  | cons u us ih =>
    intro t ht; simp only [triTables, List.mem_cons] at ht
    rcases ht with rfl | ht
    · refine depth_mergeAll 8 _ 9 fun s hs => ?_; simp only [List.mem_cons] at hs
      have hu : u.w.length ≤ 4 := h u (by simp)
      rcases hs with rfl | hs
      · exact hraw _ _ ((seam_len u.w u.w).trans (by omega))
      · have hmem : ∀ (vs : List DCol), (∀ v ∈ vs, v.w.length ≤ 4) → ∀ s ∈ rowList u vs, depth s ≤ 9 := by
          intro vs hvs s hs; induction vs with
          | nil => cases hs
          | cons v vs ihv =>
            simp only [rowList, List.mem_cons] at hs
            rcases hs with rfl | hs
            · exact hraw _ _ ((seam_len u.w v.w).trans (by have := hvs v (by simp); omega))
            · exact ihv (fun x hx => hvs x (by simp [hx])) hs
        exact hmem us (fun x hx => h x (by simp [hx])) s hs
    · exact ih (fun x hx => h x (by simp [hx])) t ht

private theorem depth_norm_merge (fuel : ℕ) (xs : List Table) (t : Table)
    (ht : t = Table.normTree [] (Table.mergeAll fuel xs)) (h : ∀ u ∈ xs, depth u ≤ 9) : depth t ≤ 9 := by
  rw [ht]; exact depth_normTree [] _ 8 (by rw [List.length_nil, Nat.zero_add]; exact depth_mergeAll fuel xs 9 h)

private theorem depth_half0 : depth half0Table ≤ 9 :=
  depth_norm_merge 6 (triRange 38 dcols) half0Table rfl fun t ht =>
    depth_triTables_le dcols (fun c hc => of_decide_eq_true (List.all_eq_true.mp cols_len c hc))
      t (triRange_append_drop 38 dcols ▸ List.mem_append_left _ ht)

private theorem depth_half1 : depth half1Table ≤ 9 :=
  depth_norm_merge 7 (triTables (dcols.drop 38)) half1Table rfl fun t ht =>
    depth_triTables_le dcols (fun c hc => of_decide_eq_true (List.all_eq_true.mp cols_len c hc))
      t (triRange_append_drop 38 dcols ▸ List.mem_append_right _ ht)

private theorem evalTable_of_toKV (t : Table) (xs : List (ℕ × ℤ))
    (heq : eqKV (Table.toKVGo 0 1 t []) xs = true) (hlen : xs.length ≤ 2048) (hd : depth t ≤ 9)
    (f : SWord → ℝ) : evalTable (fromKV xs) f = evalTable t f := by
  rw [fromKV, evalTable_mergeAll 11 _ (by simpa using hlen)]
  have hf : ((xs.map fun x => Table.mono (decode x.1) x.2).map fun t => evalTable t f).sum = evalKV xs f := by
    simp only [evalKV, List.map_map]; exact congrArg List.sum (List.map_congr_left fun p _ => evalTable_mono _ _ f)
  rw [hf, ← eqKV_eq heq]
  simpa [encS, evalKV] using evalKV_toKVGo t [] [] (by simpa using hd) f

private theorem certificate_of {m : Word → ℝ} {E : ℝ} (h : Bounds m E) (he : 0 ≤ E)
    (t0 t1 tr : Table) (xs0 xs1 : List (ℕ × ℤ))
    (h0 : evalTable (fromKV xs0) (fun w => m (toWord w)) = evalTable t0 (fun w => m (toWord w)))
    (h1 : evalTable (fromKV xs1) (fun w => m (toWord w)) = evalTable t1 (fun w => m (toWord w)))
    (hgram : 0 ≤ evalTable t0 (fun w => m (toWord w)) + evalTable t1 (fun w => m (toWord w)))
    (hrel : -(639375844 : ℝ) * E ≤ evalTable tr (fun w => m (toWord w)))
    (hcap : Table.cap (Table.plus (Table.plus (fromKV xs0) (fromKV xs1)) tr) = -35546) :
    m [] ≤ 18000 * E := by
  let f : SWord → ℝ := fun w => m (toWord w)
  have hlo : -(639375844 : ℝ) * E ≤ evalTable (Table.plus (Table.plus (fromKV xs0) (fromKV xs1)) tr) f := by
    rw [evalTable_plus, evalTable_plus, h0, h1]; linarith only [hgram, hrel]
  have hhi := evalTable_cap (Table.plus (Table.plus (fromKV xs0) (fromKV xs1)) tr) f (fun w => h.bounded (toWord w))
  rw [hcap] at hhi
  have hle := hlo.trans hhi; norm_num at hle
  have hm : (0 : ℝ) ≤ m [] := (abs_nonneg _).trans (h.bounded [])
  change 35546 * m [] ≤ 639375844 * E at hle; linarith only [hle, he, hm]

private theorem certificate {m : Word → ℝ} {E : ℝ} (h : Bounds m E) (he : 0 ≤ E) :
    m [] ≤ 18000 * E := by
  have hrev : (fun u => m (toWord (revApp u []))) = (fun u => m (toWord u)) :=
    funext fun u => by rw [revApp_eq, List.append_nil]; simpa [toWord] using h.rev (toWord u)
  refine certificate_of h he half0Table half1Table relsTable target0 target1
    (evalTable_of_toKV half0Table target0 half0_ok target0_len depth_half0 _)
    (evalTable_of_toKV half1Table target1 half1_ok target1_len depth_half1 _) ?_ ?_ final_cap_eq
  · rw [half0Table, half1Table, evalTable_normTree h.toLaw, evalTable_normTree h.toLaw, hrev,
      evalTable_mergeAll 6 _ ((triRange_len 38 dcols).trans (by decide)),
      evalTable_mergeAll 7 _ (by rw [triTables_len, List.length_drop]; have := dcols_len; omega),
      ← List.sum_append, ← List.map_append, triRange_append_drop, eval_triTables h.toLaw dcols dcols_len]
    have heq (u v : DCol) : (dot u v : ℝ) * m ((toWord u.w).reverse ++ toWord v.w) =
        ((u.a * v.a : ℤ) : ℝ) * m ((toWord u.w).reverse ++ toWord v.w) +
        ((u.b * v.b : ℤ) : ℝ) * m ((toWord u.w).reverse ++ toWord v.w) +
        ((u.c * v.c : ℤ) : ℝ) * m ((toWord u.w).reverse ++ toWord v.w) +
        ((u.d * v.d : ℤ) : ℝ) * m ((toWord u.w).reverse ++ toWord v.w) +
        ((u.e * v.e : ℤ) : ℝ) * m ((toWord u.w).reverse ++ toWord v.w) := by
      simp only [dot, int_add, int_mul, Int.cast_add, add_mul]
    simp_rw [heq, acc_add]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (h.gram dcols (fun c => toWord c.w) DCol.a) (h.gram dcols (fun c => toWord c.w) DCol.b))
      (h.gram dcols (fun c => toWord c.w) DCol.c)) (h.gram dcols (fun c => toWord c.w) DCol.d))
      (h.gram dcols (fun c => toWord c.w) DCol.e)
  · have hfn : ∀ (rg : List (List ℕ × ℤ)), (∀ g ∈ rg, g.1.length ≤ 64) →
        (expandRels rg).all (fun t => oddSWord t.1) = true →
        -(relWeight (expandRels rg) : ℝ) * E ≤ ((relTables rg).map fun t => evalTable t (fun u => m (toWord u))).sum := by
      intro rg hgl ho
      induction rg with
      | nil => simp [expandRels, relWeight, relTables]
      | cons g rg ih =>
        rcases g with ⟨ws, k⟩
        simp only [expandRels, relTables, List.map_cons, List.sum_cons, List.all_append, Bool.and_eq_true] at ho ⊢
        rw [evalTable_mergeAll 6 _ (by simpa using hgl (ws, k) (by simp)), List.map_map]
        have hge_ws : ∀ (l : List ℕ), (l.map fun w => (decode w, k)).all (fun t => oddSWord t.1) = true →
            -(relWeight (l.map fun w => (decode w, k)) : ℝ) * E ≤
              (l.map fun w => evalTable (subTable (decode w) k) (fun u => m (toWord u))).sum := by
          intro l hl
          induction l with
          | nil => simp [relWeight]
          | cons w l ihl =>
            simp only [List.map_cons, List.all_cons, Bool.and_eq_true, relWeight, List.sum_cons,
              int_add, Int.cast_add, neg_add, add_mul, natAbs_cast_eq_abs] at hl ⊢
            exact add_le_add (h.subTable_ge (decode w) k hl.1) (ihl hl.2)
        have hrel_app : ∀ (a b : List (SWord × ℤ)), relWeight (a ++ b) = relWeight a + relWeight b := by
          intro a b; induction a with | nil => simp [relWeight] | cons _ _ iha => simp [relWeight, iha, add_assoc]
        rw [hrel_app, Int.cast_add, neg_add, add_mul]
        exact add_le_add (hge_ws ws ho.1) (ih (fun x hx => hgl x (by simp [hx])) ho.2)
    have hr : -(relWeight drels : ℝ) * E ≤ evalTable relsTable (fun u => m (toWord u)) := by
      rw [relsTable, evalTable_normTree h.toLaw, hrev, evalTable_mergeAll 9 _ (by rw [relTables_len]; exact relGroups_len)]
      exact hfn relGroups (fun g hg => of_decide_eq_true (List.all_eq_true.mp relGroups_sublen g hg)) rels_odd
    rwa [rels_weight, show ((639375844 : ℤ) : ℝ) = 639375844 by norm_num] at hr

end KernelSoundness

section DilationAndCost

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private abbrev Space (H : Type*) := H × (J → H)
private def start (u : H) : Space H := (u, 0)

private def reflect (A : J → H →L[ℂ] H) (j : J) (x : Space H) : Space H :=
  (A j x.1 + x.2 j - A j (A j (x.2 j)), fun k => if k = j then x.1 - A j (x.2 j) else x.2 k)

private def letters (A : J → H →L[ℂ] H) : Letters (Space H) where
  op := reflect A
  inv j x := Prod.ext (by simp only [reflect, if_true, map_sub, map_add]; abel) <|
    funext fun k => by by_cases hk : k = j <;> simp only [reflect, hk, ite_true, ite_false, map_sub]; abel
  neg j x := Prod.ext (by simp only [reflect, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, map_neg]; abel) <|
    funext fun k => by simp only [reflect, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, map_neg]; split <;> abel

private theorem reflect_sub (A : J → H →L[ℂ] H) (j : J) (x y : Space H) :
    reflect A j (x - y) = reflect A j x - reflect A j y :=
  Prod.ext (by simp only [reflect, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, map_sub]; abel) <|
    funext fun k => by simp only [reflect, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, map_sub]; split <;> abel

private def defect (T B : H →L[ℂ] H) (x y : H) : ℝ := bil T x y - bil T (B x) (B y)

private def extended (A : J → H →L[ℂ] H) {T : H →L[ℂ] H} (ht : T.IsPositive) (hg : ∀ j, Good T (A j)) :
    Form (Space H) where
  b x y := bil T x.1 y.1 + ∑ j, defect T (A j) (x.2 j) (y.2 j)
  symm x y := congrArg₂ (· + ·) (bil_symm ht _ _) <| sum_congr rfl fun j _ =>
    congrArg₂ (· - ·) (bil_symm ht _ _) (bil_symm ht _ _)
  add x y z := by
    have h (j : J) : defect T (A j) (x.2 j + y.2 j) (z.2 j) =
        defect T (A j) (x.2 j) (z.2 j) + defect T (A j) (y.2 j) (z.2 j) := by
      rw [defect, defect, defect, map_add, bil_add_left, bil_add_left]; ring
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, h, sum_add_distrib, bil_add_left]; ring
  pos x := add_nonneg (sq_pos ht _) (sum_nonneg fun j _ => sub_nonneg.mpr ((hg j).contract _))

private theorem extended_symm (A : J → H →L[ℂ] H) {T : H →L[ℂ] H} (ht : T.IsPositive)
    (hg : ∀ j, Good T (A j)) : SymL (extended A ht hg) (letters A) := by
  intro j x y
  simp only [extended, letters, reflect]
  rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ (fun k =>
    defect T (A k) (x.2 k) (if k = j then y.1 - A j (y.2 j) else y.2 k)) (mem_univ j)]
  simp only [ite_true, ← add_assoc]
  refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun k hk => by simp only [if_neg (mem_erase.mp hk).1])
  simp only [defect, map_sub, bil_sub, bil_sub_left, bil_add, bil_add_left, (hg j).symm]; ring

private theorem extended_start (A : J → H →L[ℂ] H) {T : H →L[ℂ] H} (ht : T.IsPositive)
    (hg : ∀ j, Good T (A j)) (u : H) (y : Space H) : (extended A ht hg).b (start u) y = bil T u y.1 := by
  simp [extended, start, defect, bil]

variable [CompleteSpace H]

private theorem five_cost {D Y : Type*} [Fintype D] [Fintype Y] {F : Y → Row D H} {L : ℝ}
    (P : J → Ledger F L (Fin 2)) (u : H) (hu : sq 1 u = 1)
    (h : ∀ s : Signs, ∃ y, ∀ d, ∃ i : J, (P i).fails u (s i) y d) :
    1 ≤ 200000000000 * L := by
  choose y hy using h
  choose pick hpick using hy
  let Q := fun j => (P j).row
  let fam : J → H →L[ℂ] H := fun j => signed ((Q j).op 0)
  have e (j : J) : Good 1 (fam j) := signed_good ((Q j).effect 0) positive_one (Commute.one_right _)
  have g (s : Signs) (d : D) (j : J) : Good ((F (y s)).op d) (fam j) :=
    signed_good ((Q j).effect 0) ((F (y s)).pos d) ((P j).comm 0 (y s) d)
  have hl : 0 ≤ L := (sum_nonneg fun a _ => sum_nonneg fun t _ => sum_nonneg fun d _ => (P 0).nn a t d).trans (P 0).bound
  let X := letters fam
  let base := extended fam positive_one e
  let frm (s : Signs) (d : D) := extended fam ((F (y s)).pos d) (g s d)
  have htot (s : Signs) (v w : Space H) : ∑ d, (frm s d).b v w = base.b v w := by
    simp only [frm, base, extended, sum_add_distrib, sum_bil_op, (F (y s)).total]
    rw [sum_comm]; simp only [defect, sum_sub_distrib, sum_bil_op, (F (y s)).total]
  have hgood (s : Signs) (d : D) : SymL (frm s d) X := extended_symm fam _ _
  have hunit : base.b (start u) (start u) = 1 := by rw [extended_start]; exact hu
  let post (s : Signs) (d : D) : Space H := start u - (X.sign s).op (pick s d) (start u)
  let err (s : Signs) (d : D) : Space H := start u + (X.sign s).op (pick s d) (start u)
  have herr (s : Signs) : ∑ d, (frm s d).b (err s d) (err s d) ≤ 20 * L := by
    have h1 (d : D) : (frm s d).b (err s d) (err s d) = 4 * sq ((Q (pick s d)).op (s (pick s d)) * (F (y s)).op d) u := by
      have he : bil ((F (y s)).op d) u ((Q (pick s d)).op (s (pick s d)) u) =
          sq ((Q (pick s d)).op (s (pick s d)) * (F (y s)).op d) u := by rw [((P (pick s d)).comm (s (pick s d)) (y s) d).eq]; rfl
      have hoth (j : J) : signed ((Q j).op 1) = -signed ((Q j).op 0) := by
        have ht := (Q j).total; rw [Fin.sum_univ_two] at ht; unfold signed; rw [← ht]; abel
      have hon : ((X.sign s).op (pick s d) (start u)).1 = signed ((Q (pick s d)).op (s (pick s d))) u := by
        have : s (pick s d) = 0 ∨ s (pick s d) = 1 := by omega
        rcases this with hs | hs <;> simp [X, Letters.sign, letters, reflect, start, fam, hs, hoth]
      have hi := ((hgood s d).sign s).iso [pick s d] (start u); rw [act, act] at hi
      simp only [err]
      rw [Form.add, Form.add', Form.add', hi, Form.symm _ ((X.sign s).op (pick s d) (start u)) (start u),
        extended_start, extended_start, hon, signed_apply, bil_sub, bil_add, he]; simp only [start]; ring
    rw [sum_congr rfl fun d _ => h1 d]
    calc _ ≤ ∑ d, 4 * ∑ j, (P j).cost (s j) (y s) d := sum_le_sum fun d _ =>
        mul_le_mul_of_nonneg_left ((hpick s d).trans (single_le_sum (fun j _ => (P j).nn (s j) (y s) d) (mem_univ (pick s d)))) (by norm_num)
      _ ≤ _ := by
        rw [← mul_sum, sum_comm]
        have he := sum_le_sum (s := univ) fun j _ => (P j).reply_cost (s j) (y s)
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at he; linarith only [he]
  have hneg (s : Signs) (d : D) : (X.sign s).op (pick s d) (post s d) = -post s d := by
    have hsub (v w : Space H) : (X.sign s).op (pick s d) (v - w) = (X.sign s).op (pick s d) v - (X.sign s).op (pick s d) w := by
      by_cases hs : s (pick s d) = 0 <;> simp only [X, Letters.sign, letters, hs, ite_true, ite_false, reflect_sub]; abel
    simp only [post]; rw [hsub, (X.sign s).inv, neg_sub]
  have hpe (s : Signs) (d : D) : (frm s d).b (post s d) (post s d) =
      4 * (frm s d).b (start u) (start u) - (frm s d).b (err s d) (err s d) := by
    have hi := ((hgood s d).sign s).iso [pick s d] (start u); rw [act, act] at hi
    simp only [post, err, Form.add, Form.add', Form.sub, Form.sub', hi]; ring
  let m (w : Word) : ℝ := ∑ s, ∑ d, branch (frm s d) (X.sign s) (post s d) (pick s d) w
  let E : ℝ := 120 * 32 * (1 / 50000 + 200001 * (20 * L))
  have hm_law : Law m := {
    erase := fun a v w => sum_congr rfl fun s _ => sum_congr rfl fun d _ =>
      (branch_law _ _ _ _ ((hgood s d).sign s) (hneg s d)).erase a v w
    rev := fun w => sum_congr rfl fun s _ => sum_congr rfl fun d _ =>
      (branch_law _ _ _ _ ((hgood s d).sign s) (hneg s d)).rev w
    head := fun w => by
      simp only [m, ← sum_neg_distrib]
      exact sum_congr rfl fun s _ => sum_congr rfl fun d _ =>
        (branch_law _ _ _ _ ((hgood s d).sign s) (hneg s d)).head w
    symm := fun π hπ w => sum_congr rfl fun s _ => sum_congr rfl fun d _ =>
      (branch_law _ _ _ _ ((hgood s d).sign s) (hneg s d)).symm π hπ w }
  have hm_bd (w : Word) : |m w| ≤ m [] := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_))
    simp only [branch, act, List.map_nil, cond_const]
    rw [← cond_const (pick s d)]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun π _ => ?_)
    split; exacts [((hgood s d).sign s).bounded _ _, by rw [abs_zero]]
  have hm_par (w : Word) (ho : ∃ j, Odd (w.count j)) : |∑ j : J, m (w.map (Equiv.swap 0 j))| ≤ E := by
    have hsw : ∑ j : J, m (w.map (Equiv.swap 0 j)) =
        ∑ π : Perm, ∑ s, ∑ d, (frm s d).b (post s d) (act (X.sign s) (w.map π) (post s d)) := by
      simp only [m]; rw [sum_comm, sum_comm (γ := Perm)]
      refine sum_congr rfl fun s _ => ?_; rw [sum_comm, sum_comm (γ := Perm)]
      exact sum_congr rfl fun d _ => by
        simp only [branch, List.map_map]
        exact cond_cosets (pick s d) (fun π => (frm s d).b (post s d) (act (X.sign s) (w.map π) (post s d)))
    rw [hsw]
    have hπ (π : Perm) : |∑ s, ∑ d, (frm s d).b (post s d) (act (X.sign s) (w.map π) (post s d))| ≤
        32 * (1 / 50000 + 200001 * (20 * L)) := by
      have hrep (s : Signs) : |(∑ d, (frm s d).b (post s d) (act (X.sign s) (w.map π) (post s d))) -
          4 * base.b (start u) (act (X.sign s) (w.map π) (start u))| ≤ 1 / 50000 + 200001 * (20 * L) := by
        rw [← htot s, mul_sum, ← sum_sub_distrib]
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun d _ =>
          ((hgood s d).sign s).approx (w.map π) (start u) ((X.sign s).op (pick s d) (start u))).trans ?_)
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, htot, hunit, mul_one]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (herr s) (by norm_num))
      have g := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) fun s _ => hrep s)
      rw [sum_sub_distrib, ← mul_sum, parity_zero base X (start u) π w ho, mul_zero, sub_zero,
        sum_const, card_univ, sign_count, nsmul_eq_mul, Nat.cast_ofNat] at g
      exact g
    have g := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) fun π _ => hπ π)
    rw [sum_const, card_univ, perm_count, nsmul_eq_mul, Nat.cast_ofNat, ← mul_assoc] at g
    exact g
  have hm_gram : ∀ {α : Type} (p : List α) (w : α → Word) (c : α → ℤ),
      0 ≤ acc p fun i => acc p fun j => ((c i * c j : ℤ) : ℝ) * m ((w i).reverse ++ w j) := by
    intro α p w c
    simp only [m, branch, condSum, mul_sum, acc_finset]
    refine sum_nonneg fun s _ => sum_nonneg fun d _ => sum_nonneg fun π _ => ?_
    by_cases hπ : π 0 = pick s d
    · simp only [if_pos hπ]; exact ((hgood s d).sign s).gram (post s d) π p w c
    · simp [hπ, acc]
  have hm0 : 24 * 32 * (4 - 20 * L) ≤ m [] := by
    have he := sum_le_sum (s := univ) fun s _ => herr s
    rw [sum_const, card_univ, sign_count, nsmul_eq_mul, Nat.cast_ofNat] at he
    simp only [m, branch, act, List.map_nil, cond_const, hpe, ← mul_sum, sum_sub_distrib,
      htot, hunit, sum_const, card_univ, sign_count, nsmul_eq_mul, Nat.cast_ofNat]
    linarith only [he]
  have hcert := certificate ⟨hm_law, hm_bd, hm_par, hm_gram⟩ (by dsimp only [E]; positivity)
  dsimp only [E] at hcert; linarith only [hm0, hcert, hl]

end DilationAndCost
end Five

private theorem five_winner_side {m n : ℕ} {Y B : Type*} [Fintype Y] [Fintype B]
    {G : Game (Fin m) Y (Fin n) B} {W : ℝ} (hw : Scale G W) (hc : G.coValue = 1)
    (hm : m ≤ 5) (hn : n ≤ 2) : Winner G := by
  obtain ⟨hx, _, ha, _⟩ := inhabited_of_perfect hc
  obtain ⟨x, hsurj⟩ := cover_fin (Fin.pos_iff_nonempty.mpr hx) hm
  have hM : 1 ≤ 200000000000 * W := one_le_mul_of_one_le_of_one_le (by norm_num) hw.one
  by_contra hnw
  refine hnw (perfect_of_uniform_loss hM hc (.inr (uniform_loss hM fun H _ _ _ S => ?_)))
  rw [mul_assoc]
  let l (j : Five.J) : Labels G (x j) (Fin 2) := pad (Fin.pos_iff_nonempty.mpr ha) hn (x j)
  refine Five.five_cost (fun j => account S (l j) hw) S.ψ (unit_sq S) fun s => ?_
  obtain ⟨y, hy⟩ := blocked_list hsurj (positive_total hc) hnw (fun j => (l j).pick (s j))
  exact ⟨y, fun d => let ⟨i, hi⟩ := hy d; ⟨i, account_fails S (l i) hw hi⟩⟩

/-- In every perfect separation the binary side needs at least six questions. -/
theorem binary_needs_six (C : CGame) (hc : C.coValue = 1) (hq : C.qValue < 1) :
    (C.nA ≤ 2 → 6 ≤ C.nX) ∧ (C.nB ≤ 2 → 6 ≤ C.nY) := by
  have hn : ¬ ((C.nX ≤ 5 ∧ C.nA ≤ 2) ∨ (C.nY ≤ 5 ∧ C.nB ≤ 2)) := by
    rintro (⟨hx, ha⟩ | ⟨hy, hb⟩)
    · exact hq.ne (five_winner_side (game_scale C) hc hx ha).values.2
    · exact hq.ne (Winner.back (five_winner_side (game_scale C).flip (flip_one (G := C.toGame) hc) hy hb)).values.2
  omega

/-- Specialized to the asymmetric answer pair. -/
theorem three_two_six (C : CGame) (hc : C.coValue = 1) (hq : C.qValue < 1)
    (ha : C.nA ≤ 3) (hb : C.nB ≤ 2) : 4 ≤ C.nX ∧ 6 ≤ C.nY :=
  ⟨(small_answers_questions C hc hq ha (by omega)).1, (binary_needs_six C hc hq).2 hb⟩

/-! ## Combining the obstructions: local products, total size, and bit bounds -/

private theorem basic_sizes (C : CGame) (hc : C.coValue = 1) (hq : C.qValue < 1) :
    3 ≤ C.nX ∧ 3 ≤ C.nY ∧ 2 ≤ C.nA ∧ 2 ≤ C.nB := by
  have h : ¬ Winner C.toGame := fun e => hq.ne e.values.2
  have h' : ¬ Winner (flip C.toGame) := fun e => h e.back
  have he := flip_one (G := C.toGame) hc; have hw := game_scale C
  have : ¬ C.nX ≤ 2 := fun g => h (pair_winner hw hc g)
  have : ¬ C.nY ≤ 2 := fun g => h' (pair_winner hw.flip he g)
  have : ¬ C.nA ≤ 1 := fun g => h (solo_winner hw hc g)
  have : ¬ C.nB ≤ 1 := fun g => h' (solo_winner hw.flip he g)
  omega

private theorem side_size {m k : ℕ} (hm : 3 ≤ m) (hk : 2 ≤ k)
    (h₃ : m ≤ 3 → 4 ≤ k) (h₂ : k ≤ 2 → 6 ≤ m) : 12 ≤ m * k := by
  rcases le_or_gt k 2 with h | h
  · exact Nat.mul_le_mul (h₂ h) hk
  rcases le_or_gt m 3 with g | g
  · exact Nat.mul_le_mul hm (h₃ g)
  exact Nat.mul_le_mul g h

/-- A lower bound for each local question-answer product separately. -/
theorem local_products (C : CGame) (hc : C.coValue = 1) (hq : C.qValue < 1) :
    12 ≤ C.nX * C.nA ∧ 12 ≤ C.nY * C.nB := by
  obtain ⟨hx, hy, ha, hb⟩ := basic_sizes C hc hq
  obtain ⟨u, v⟩ := three_needs_four C hc hq
  obtain ⟨p, q⟩ := binary_needs_six C hc hq
  exact ⟨side_size hx ha u p, side_size hy hb v q⟩

/-- Minimum number of possible tuples, counting zero-weight question pairs as well. -/
theorem total_size (C : CGame) (hc : C.coValue = 1) (hq : C.qValue < 1) :
    144 ≤ C.nX * C.nY * C.nA * C.nB := by
  obtain ⟨hx, hy⟩ := local_products C hc hq
  rw [mul_right_comm C.nX, mul_assoc]; exact Nat.mul_le_mul hx hy

/-- Unrounded cost in bits, with one logarithm for each alphabet. -/
theorem total_bits (C : CGame) (hc : C.coValue = 1) (hq : C.qValue < 1) :
    Real.logb 2 144 ≤ Real.logb 2 C.nX + Real.logb 2 C.nY +
      Real.logb 2 C.nA + Real.logb 2 C.nB := by
  have h : (144 : ℝ) ≤ (C.nX : ℝ) * C.nY * C.nA * C.nB := by exact_mod_cast total_size C hc hq
  obtain ⟨hx, hy, ha, hb⟩ := basic_sizes C hc hq
  have h' := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) h
  rwa [Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity)] at h'

/-- Rounding up the fixed binary encoding of each alphabet separately. -/
theorem fixed_bits (C : CGame) (hc : C.coValue = 1) (hq : C.qValue < 1) :
    8 ≤ Nat.clog 2 C.nX + Nat.clog 2 C.nY + Nat.clog 2 C.nA + Nat.clog 2 C.nB := by
  refine le_trans (show 8 ≤ Nat.clog 2 144 by decide) ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr ?_)
  rw [pow_add, pow_add, pow_add]
  exact (total_size C hc hq).trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _))
    (Nat.le_pow_clog (by decide) _)) (Nat.le_pow_clog (by decide) _))

end
end MIPStar.LowerBd
