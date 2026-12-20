import Connes.Dinur.Block

/-! Correlated repetition for the two capped schedules. Scale the
log loss by M / δ and the square root of the conditional error by
M / sqrt δ. The pointwise hypotheses below come from the two
analytic inequalities in the proof, before relaxing to Cauchy.
The integers provided by the certificate need only upper bound
the required square roots. No numerical approximation is trusted. -/
namespace MIPStar.Connes.Dinur.Rate
open Block
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

theorem move {r x d v m : ℝ} (hm : 0 < m) (base : m ≤ r)
    (bound : r ≤ x) (v0 : 0 ≤ v) (v1 : v ≤ m)
    (h : r * (max 0 (m-d))^2 ≤ v^2*x) :
    (m-v)^2 ≤ d^2 + m*(x-r) := by
  have pos := hm.trans_le base
  have z : 0 ≤ x-r := sub_nonneg.mpr bound
  have a : (max 0 (m-d))^2 ≤ v^2+v*(x-r) := by
    apply le_of_mul_le_mul_left _ pos
    linarith only [h, mul_nonneg (mul_nonneg v0 z) (sub_nonneg.mpr (v1.trans base))]
  have b : max 0 (m-d) ≤ v+(x-r)/2 := by
    nlinarith only [a, sq_nonneg (x-r),z,v0]
  have k : (m-v)*((m-v)-d) ≤ (m-v)*((x-r)/2) := by
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr v1)
    linarith only [b,le_max_right (0:ℝ) (m-d)]
  linarith only [k,sq_nonneg (m-v-d),mul_nonneg v0 z]

def Bounds (a b n : ℕ) (X d : ℕ → ℝ) : Prop :=
  ∀ i : ℕ, i < n →
    d i ^ 2 ≤ (M:ℝ)*(X (i+1)-X i) ∧
    (max 0 ((M:ℝ)-d i))^2*(n-(i:ℝ))*b ≤ a*(M:ℝ)*X i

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
  have bud := move mm lo start (Nat.cast_nonneg v) hi bound
  have floor : inc v * M ≤ (M-v)^2 := Nat.div_mul_le_self _ _
  have cast : (↑(inc v):ℝ) * M ≤ ((M:ℝ)-v)^2 := by
    have a' : (↑(inc v):ℝ) * M ≤ ↑((M-v)^2:ℕ) := by exact_mod_cast floor
    rwa [Nat.cast_pow,Nat.cast_sub hv] at a'
  rw [Nat.cast_add]
  apply le_of_mul_le_mul_left _ mm
  linarith only [cast,bud,hd]

def check (a b goal : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [],x,_ => Nat.ble goal x
  | _::_,_,0 => false
  | v::vs,x,t+1 =>
    Nat.ble v M && Nat.ble (a*M*x) ((t+1)*b*v^2) && check a b goal vs (x+inc v) t

theorem run {a b n g : ℕ} {X d : ℕ → ℝ} (H : Bounds a b n X d)
    (mono : Monotone X) (ha : 0 < a)
    {vs : List ℕ} {i x t : ℕ} (time : i+t=n) (base : M ≤ x)
    (start : (x:ℝ) ≤ X i) (cert : check a b g vs x t = true) :
    (g:ℝ) ≤ X n := by
  induction vs generalizing i x t with
  | nil =>
    rw [check] at cert
    have h : g ≤ x := Nat.ble_eq.mp cert
    exact (show (g:ℝ) ≤ x by exact_mod_cast h).trans (start.trans (mono (by omega)))
  | cons v vs ih =>
    cases t with
    | zero => simp [check] at cert
    | succ t =>
      simp only [check,Bool.and_eq_true,Nat.ble_eq] at cert
      exact ih (by omega) (base.trans (Nat.le_add_right _ _))
        (single H ha base start time cert.1.1 cert.1.2) cert.2

#print axioms move
#print axioms single
#print axioms run
end
end MIPStar.Connes.Dinur.Rate
