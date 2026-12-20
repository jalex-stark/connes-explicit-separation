import Connes.GapFormal.Schedules

/-! costproduct.tex, eq:rate. Integer iteration at scale 10⁸. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First.RateCert
open Connes.Dinur
set_option maxHeartbeats 900000

/-- Scale in the last paragraph of costfirst.tex (eq:rate). -/
def M : ℕ := 100000000
/-- The integer scale is positive (eq:rate). -/
lemma Mpos : 0 < M := by decide

/-- Truncated increment (eq:rate). -/
def inc (v : ℕ) := (M-v)^2/M

/-- eq:rate with the scale of sec:intermediate. -/
def Bounds (a b n : ℕ) (X d : ℕ → ℝ) : Prop :=
  ∀ i : ℕ, i < n →
    d i ^ 2 ≤ (M:ℝ)*(X (i+1)-X i) ∧
    (max 0 ((M:ℝ)-d i))^2*(n-(i:ℝ))*b ≤ a*(M:ℝ)*X i

/-- Integer move from Dinur.Rate.single, scaled up by a factor of 100 (eq:rate). -/
theorem single {a b n r v i t : ℕ} {X d : ℕ → ℝ}
    (H : Bounds a b n X d) (ha : 0 < a) (base : M ≤ r) (start : (r:ℝ) ≤ X i)
    (time : i + (t+1) = n) (hv : v ≤ M) (root : a*M*r ≤ (t+1)*b*v^2) :
    (↑(r + inc v) : ℝ) ≤ X (i+1) := by
  have mm : 0 < (M:ℝ) := by exact_mod_cast Mpos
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

/-- A block ends only when both the target and remaining time check out (eq:rate). -/
def check (j a b goal : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [],x,t => Nat.ble goal x && decide (t = j)
  | _::_,_,0 => false
  | v::vs,x,t+1 =>
    Nat.ble v M && Nat.ble (a*M*x) ((t+1)*b*v^2) && check j a b goal vs (x+inc v) t

/-- Check one segment of the iteration, retaining the index for the next (eq:rate). -/
theorem run {a b n g j u : ℕ} {X d : ℕ → ℝ} (H : Bounds a b n X d)
    (mono : Monotone X) (ha : 0 < a)
    {vs : List ℕ} {i x t : ℕ} (time : i+t=n) (base : M ≤ x)
    (stop : j + u = n) (start : (x:ℝ) ≤ X i) (cert : check u a b g vs x t = true) :
    (g:ℝ) ≤ X j := by
  induction vs generalizing i x t with
  | nil =>
    simp only [check,Bool.and_eq_true,Nat.ble_eq,decide_eq_true_eq] at cert
    have h : g ≤ x := cert.1
    exact (show (g:ℝ) ≤ x by exact_mod_cast h).trans (start.trans (mono (by omega)))
  | cons v vs ih =>
    cases t with
    | zero => simp [check] at cert
    | succ t =>
      simp only [check,Bool.and_eq_true,Nat.ble_eq] at cert
      exact ih (by omega) (base.trans (Nat.le_add_right _ _))
        (single H ha base start time cert.1.1 cert.1.2) cert.2

/-- Transport the existing exposure bound at scale 10⁶ (eq:rate). -/
lemma large {a b n : ℕ} {X d : ℕ → ℝ} (h : Rate.Bounds a b n X d) :
    Bounds a b n (fun i => 100*X i) (fun i => 100*d i) := by
  intro i hi
  obtain ⟨p,q⟩ := h i hi
  have e : max 0 ((M:ℝ)-100*d i) = 100 * max 0 ((Block.M:ℝ)-d i) := by
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 100),mul_zero]
    norm_num [Block.M,M,mul_sub]
  rw [e]
  norm_num only [Block.M,M,Nat.cast_ofNat] at p q ⊢
  constructor
  · linarith only [p]
  · linarith only [q]

/-- Block invariant at γ = 2048/217 (eq:rate). -/
def Span (i x j y : ℕ) : Prop :=
  ∀ {X d : ℕ → ℝ}, Bounds 2048 217 65536 X d → Monotone X → (x:ℝ) ≤ X i → (y:ℝ) ≤ X j

/-- Concatenate two verified spans of the rate recurrence (eq:rate). -/
lemma Span.trans {i x j y k z : ℕ} (a : Span i x j y) (b : Span j y k z) :
    Span i x k z := fun h m l => b h m (a h m l)

/-- Convert an accepted integer segment into a bound for the real recurrence (eq:rate). -/
theorem segment {i x j y t u : ℕ} (vs : List ℕ)
    (time : i+t=65536) (base : M ≤ x) (stop : j+u=65536)
    (cert : check u 2048 217 y vs x t = true) : Span i x j y :=
  fun h m start => run h m (by decide) time base stop start cert

#print axioms segment
#print axioms large
end MIPStar.GapFormal.ScalePrice.First.RateCert
