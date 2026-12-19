import Connes.MuxTrace
import Connes.SquarePrecision
import Connes.GyzInterface

/-! Whole disagreement of two projective bits. In the rectangular representation,
the two error blocks are orthogonal even for unequal local dimensions. -/
namespace MIPStar.Connes.Phase3Gap
open Square Matrix Finset AltPort Mux
noncomputable section
variable {d k : ℕ} {A B X Y : Type} [Fintype A] [Fintype B]

theorem complement (p : Meter Bool d) (s : Bool) :
    p.P (!s) = 1 - p.P s := by
  rw [eq_sub_iff_add_eq]
  cases s <;> simpa [Fintype.sum_bool, add_comm] using p.ok.total

theorem split_norm (p : Meter Bool d) (q : Meter Bool k) (T : Rect d k) (s : Bool) :
    size (p.P s*T - T*q.P s)^2 =
      size (p.P s*T*q.P (!s))^2 + size (p.P (!s)*T*q.P s)^2 := by
  have h : p.P s*T - T*q.P s = p.P s*T*q.P (!s) - p.P (!s)*T*q.P s := by
    rw [complement, complement, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
      Matrix.one_mul, Matrix.mul_one]
    abel
  have ortho : (p.P s*T*q.P (!s))ᴴ * (p.P (!s)*T*q.P s) = 0 := by
    rw [conjTranspose_mul, conjTranspose_mul, p.ok.adj]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (p.P s) (p.P (!s)), p.ok.orth s (!s) (by cases s <;> decide)]
    simp
  rw [h, size, rectHSNorm_sub_sq, ortho, matrixTraceReal_gram, matrixTraceReal_gram]
  simp [size, matrixTraceReal]

/-- Each bit error costs its actual probability. The sum of the two error
probabilities is bounded by a single question's miss probability. -/
theorem parity_le (p : Meter A d) (q : Meter B k) (T : Rect d k)
    (f : A → Bool) (g : B → Bool) (s : Bool) {G : Game X Y A B} {c : Corr X Y A B}
    {x : X} {y : Y} (hr : ∀ a b, size (p.P a*T*q.P b)^2 = c x y a b)
    (ok : ∀ a b, G.V x y a b = true → f a = g b) :
    size ((p.post f).P s*T - T*(q.post g).P s)^2 ≤ missProb G c x y := by
  rw [split_norm, coarse_sq, coarse_sq, missProb, ← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  have hn : 0 ≤ c x y a b := (hr a b) ▸ sq_nonneg _
  rw [hr]
  by_cases h : G.V x y a b = true
  · rw [if_pos h, ok a b h]
    cases s <;> cases g b <;> simp
  · rw [if_neg h]
    cases s <;> cases f a <;> cases g b <;> simp [hn]

theorem parity_close (p : Meter A d) (q : Meter B k) (T : Rect d k)
    (f : A → Bool) (g : B → Bool) (s : Bool) {G : Game X Y A B} {c : Corr X Y A B}
    {x : X} {y : Y} {r w : ℕ} (hr : ∀ a b, size (p.P a*T*q.P b)^2 = c x y a b)
    (ok : ∀ a b, G.V x y a b = true → f a = g b)
    (hm : missProb G c x y ≤ 2^w * Crown.tiny (r*2+w)) :
    Square.Close (Crown.tiny r) ((p.post f).P s * T) (T * (q.post g).P s) :=
  to_amplitude (w:=w) (rectHSNorm_nonneg _ _) ((parity_le p q T f g s hr ok).trans hm)

/-- If the two off-diagonal amplitudes are each at most ρ we may use
a multiplier of 1.415, a rational upper bound for √2. -/
theorem paired (p : Meter Bool d) (q : Meter Bool k) (T : Rect d k) (s : Bool)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : size (p.P s*T*q.P (!s)) ≤ ρ) (e : size (p.P (!s)*T*q.P s) ≤ ρ) :
    Square.Close (283/200 * ρ) (p.P s*T) (T*q.P s) := by
  apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) (by positivity : 0 ≤ 283/200 * ρ)).mp
  rw [split_norm]
  have h1 := pow_le_pow_left₀ (rectHSNorm_nonneg _ _) h 2
  have h2 := pow_le_pow_left₀ (rectHSNorm_nonneg _ _) e 2
  nlinarith only [h1,h2,sq_nonneg ρ]

#print axioms split_norm
#print axioms parity_close
#print axioms paired
end
end MIPStar.Connes.Phase3Gap
