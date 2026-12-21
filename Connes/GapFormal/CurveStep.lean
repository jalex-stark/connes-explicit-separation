import Connes.Dinur.Rate

/-! Integer lower bounds for eq:rate (costfirst.tex and PRODUCT_CODE.md §4).
Use one scale for both schedules. Two rounded Newton steps starting from
the previous root are enough. We check each proposed root by squaring,
so even a poor seed can only cause an early stop or a weaker bound. -/
noncomputable section
namespace MIPStar.GapFormal.RateCert
open Connes.Dinur
set_option maxHeartbeats 900000

private def M : ℕ := 1000000000
private def inc (v : ℕ) := (M-v)^2/M

private def newton (p q w : ℕ) := (w + p/(q*w))/2 + 1

/-- With t steps left, take at most k of them, starting at the lower bound x. -/
def advance (a b : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, x, _ => x
  | k+1, t, x, w =>
    let v := newton (a*M*x) (t*b) (newton (a*M*x) (t*b) w)
    if Nat.ble v M && Nat.ble (a*M*x) (t*b*v^2) then
      advance a b k (t-1) (x+inc v) v
    else x

/-- eq:rate with the scale of sec:intermediate. -/
private def Bounds (a b n : ℕ) (X d : ℕ → ℝ) : Prop :=
  ∀ i : ℕ, i < n →
    d i ^ 2 ≤ (M:ℝ)*(X (i+1)-X i) ∧
    (max 0 ((M:ℝ)-d i))^2*(n-(i:ℝ))*b ≤ a*(M:ℝ)*X i

/-- Integer move from Dinur.Rate.single, scaled up by a factor of 1000 (eq:rate). -/
private theorem single {a b n r v i t : ℕ} {X d : ℕ → ℝ}
    (H : Bounds a b n X d) (ha : 0 < a) (base : M ≤ r) (start : (r:ℝ) ≤ X i)
    (time : i + (t+1) = n) (hv : v ≤ M) (root : a*M*r ≤ (t+1)*b*v^2) :
    (↑(r + inc v) : ℝ) ≤ X (i+1) := by
  have mm : 0 < (M:ℝ) := by norm_num [M]
  have lo : (M:ℝ) ≤ r := by exact_mod_cast base
  have hi : (v:ℝ) ≤ M := by exact_mod_cast hv
  obtain ⟨hd,hs⟩ := H i (by omega)
  have endtime : (n:ℝ)-i = ↑(t+1:ℕ) := by
    rw [sub_eq_iff_eq_add',← Nat.cast_add,time]
  rw [endtime] at hs
  have good : (a:ℝ)*M*r ≤ ↑(t+1:ℕ)*b*(v:ℝ)^2 := by exact_mod_cast root
  let w := max 0 ((M:ℝ)-d i)
  have bound : (r:ℝ)*w^2 ≤ (v:ℝ)^2*X i := by
    apply le_of_mul_le_mul_left _ (show 0 < (a:ℝ)*M by positivity)
    change w^2 * _ * _ ≤ _ at hs
    linarith only [mul_le_mul_of_nonneg_right good (sq_nonneg w),
      mul_le_mul_of_nonneg_left hs (sq_nonneg (v:ℝ))]
  have bud := Rate.move mm lo start (Nat.cast_nonneg v) hi bound
  have floor : inc v * M ≤ (M-v)^2 := Nat.div_mul_le_self _ _
  have cast : (↑(inc v):ℝ) * M ≤ ((M:ℝ)-v)^2 := by
    have a' : (↑(inc v):ℝ) * M ≤ ↑((M-v)^2:ℕ) := by exact_mod_cast floor
    rwa [Nat.cast_pow,Nat.cast_sub hv] at a'
  rw [Nat.cast_add]
  apply le_of_mul_le_mul_left _ mm
  linarith only [cast,bud,hd]

/-- Transport the existing exposure bound at scale 10⁶ (eq:rate). -/
private lemma large {a b n : ℕ} {X d : ℕ → ℝ} (h : Rate.Bounds a b n X d) :
    Bounds a b n (fun i => 1000*X i) (fun i => 1000*d i) := by
  intro i hi
  obtain ⟨p,q⟩ := h i hi
  have e : max 0 ((M:ℝ)-1000*d i) = 1000 * max 0 ((Block.M:ℝ)-d i) := by
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1000),mul_zero]
    norm_num [Block.M,M,mul_sub]
  rw [e]
  norm_num only [Block.M,M,Nat.cast_ofNat] at p q ⊢
  constructor
  · linarith only [p]
  · linarith only [q]

private theorem run {a b n k t i x w : ℕ} {X d : ℕ → ℝ} (h : Bounds a b n X d)
    (m : Monotone X) (ha : 0 < a) (len : k ≤ t) (time : i+t = n)
    (base : M ≤ x) (start : (x:ℝ) ≤ X i) : (advance a b k t x w : ℝ) ≤ X n := by
  induction k generalizing t i x w with
  | zero => exact start.trans (m (by omega))
  | succ k ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [advance]
      split
      next ok =>
        simp only [Bool.and_eq_true,Nat.ble_eq] at ok
        exact ih (i:=i+1) (by omega) (by omega) (base.trans (Nat.le_add_right _ _))
          (single h ha base start time ok.1 ok.2)
      exact start.trans (m (by omega))

/-- After the last certified step, monotonicity covers the remaining rounds. -/
theorem bound {a b n : ℕ} {X d : ℕ → ℝ} (h : Rate.Bounds a b n X d)
    (m : Monotone X) (start : (Block.M:ℝ) ≤ X 1) (k w g : ℕ)
    (ha : 0 < a) (len : k < n) (cert : g ≤ advance a b k (n-1) 1000000000 w) :
    (g:ℝ) ≤ 1000 * X n := by
  have l : (M:ℝ) ≤ 1000 * X 1 := by
    norm_num [M,Block.M] at start ⊢
    linarith
  exact (Nat.cast_le.mpr cert).trans (run (large h)
    (fun i j hij => mul_le_mul_of_nonneg_left (m hij) (by norm_num)) ha
    (by omega) (by omega) le_rfl l)

end MIPStar.GapFormal.RateCert
