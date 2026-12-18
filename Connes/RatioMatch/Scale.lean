module

public import Connes.FullCap.Amount
public import Connes.CapPrice.Weighted
public import Connes.Snap.Model
public import Connes.HighClip.Prepare

@[expose] public section
/-!
# The actual aspect ratio of the column

All root tolerances are in the normalization of the input dimension.
Multiply by √d/√m when testing on the stack and undo that change when
compressing. Only the fixed floor ρ needs a worst-case dimension bound.
-/
namespace MIPStar.Connes.RatioMatch
open Matrix ThomGame.Analysis Crown Terminal
open FullCap (price)
open scoped Matrix.Norms.L2Operator
noncomputable section

def ratio (d m : ℕ) : ℝ := Real.sqrt d / Real.sqrt m

def window (d m : ℕ) (w : Window) : Window :=
  {w with buffer:=ratio d m*w.buffer, root:=ratio d m*w.root, mixed:=ratio d m*w.mixed}

def budget (w : Window) := 9/1024 * (3*w.rho + 128*CapPrice.limit w)

variable {d m : ℕ} [NeZero m] [NeZero d]

theorem pos : 0 < ratio d m :=
  div_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d)))
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos m)))

omit [NeZero d] [NeZero m] in
theorem sq_ratio (d m : ℕ) : ratio d m ^ 2 = d / (m:ℝ) := by
  rw [ratio, div_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]

omit [NeZero d] in
theorem times : Real.sqrt (m:ℝ) * ratio d m = Real.sqrt d := by
  have hm : 0 < Real.sqrt (m:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos m))
  exact mul_div_cancel₀ _ hm.ne'

theorem cancel : Real.sqrt (m / (d:ℝ)) * ratio d m = 1 := by
  have hm : 0 < Real.sqrt (m:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos m))
  have hd : 0 < Real.sqrt (d:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
  rw [Real.sqrt_div (Nat.cast_nonneg _),ratio]
  field_simp

omit [NeZero d] in
theorem price_le (hm : m ≤ 3*d) (w : Window) :
    CapPrice.budget (window d m w) ≤ ratio d m ^2 * budget w := by
  have ht : (1:ℝ) ≤ ratio d m ^ 2 * 3 := by
    rw [sq_ratio,div_mul_eq_mul_div,le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos m)),one_mul,mul_comm]
    exact_mod_cast hm
  have h₁ : 0 ≤ w.rho := (tiny_pos _).le
  have e : CapPrice.limit (window d m w) = ratio d m ^2 * CapPrice.limit w := by
    simp only [CapPrice.limit,window,Window.steps]
    ring
  rw [CapPrice.budget,CapPrice.unitCost,e,budget]
  change 9/1024*(w.rho + 128 * _) ≤ _
  linarith only [mul_le_mul_of_nonneg_right ht h₁]

end
end MIPStar.Connes.RatioMatch
