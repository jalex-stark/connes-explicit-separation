import Connes.TritAnswer
import Connes.TritGame

/-! TRIT §3. A binary answer agreeing with one of three alternatives
transports its projection across the state. The cost is three amplitudes. -/
namespace MIPStar.Connes.Trit

open Matrix Square Win
noncomputable section

variable {d k n m : ℕ} {δ : ℝ} {T : Rect d k} {c : Board n m}

theorem pick_other (U : M d) (p : K) : pick U (opp p) = 1 - pick U p := by
  fin_cases p
  · rfl
  · change U = 1-(1-U)
    abel

theorem compl {P : M d} {Q : M k} (g : Close δ (P*T) (T*Q)) :
    Close δ ((1-P)*T) (T*(1-Q)) := by
  rw [Close,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,
      sub_sub_sub_cancel_left]
  exact g.symm

theorem coincide (P : Obs d) (Q : Obs k) (i : J) (j : K)
    (h : ∀ a b, ¬ (b = j ↔ a = i) → size (face P a*T*reply Q b) ≤ δ) :
    Close (3*δ) (face P i*T) (T*reply Q j) := by
  have t (a : J) : Close δ (if a = i then face P a*T else 0) (face P a*T*reply Q j) := by
    by_cases e : a = i
    · have r := h a (opp j) (fun g => diff j (g.mpr e))
      rw [if_pos e,Close]
      rw [reply,pick_other,Matrix.mul_sub,Matrix.mul_one] at r
      exact r
    · rw [if_neg e]
      apply Close.symm
      rw [Close,sub_zero]
      exact h a j (fun g => e (g.mp rfl))
  have z := Close.sum t
  rw [← Matrix.sum_mul,← Matrix.sum_mul,total,Matrix.one_mul] at z
  simpa [Square.J] using z

/-- Rectangular model of a compressed strategy with small losing amplitudes. -/
structure Probe (c : Board n m) (T : Rect d k) (δ : ℝ) where
  P : A n m → Obs d
  Q : B m → Obs k
  pos : 0 ≤ δ
  bad : ∀ x y, (x,y) ∈ (spec c).pairs → ∀ a b, test c x y a b = false →
    size (face (P x) a*T*reply (Q y) b) ≤ δ

namespace Probe
variable (s : Probe c T δ)

end Probe
end
end MIPStar.Connes.Trit
