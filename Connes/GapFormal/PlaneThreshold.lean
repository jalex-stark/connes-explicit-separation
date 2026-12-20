import Connes.GapFormal.PlaneRectangle

/-! costdirections.tex. Integer parameters of the asymmetric locator for degree 14. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Plane
open Wire Finset Polynomial Polynomial.Bivariate
open scoped Classical Polynomial
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] {a b d m n : ℕ}

open Signal (Draw)
open Grove.Decode SumTest
variable [Fintype F]
local notation "μ" => (Draw.uniform F)
local notation "δ₀" => Grove.Decode.miss

/-- Discrepancy threshold for the plane contraction (sec:directions). -/
def cutoff : ℝ := 207/1000
/-- Chosen lower bound on half the polynomial relative distance (sec:directions). -/
def ell : ℝ := 4999/10000

/-- The plane threshold is positive (sec:directions). -/
lemma cutoff_pos : 0 < cutoff := by norm_num [cutoff]
/-- Verify the quadratic separation of the two threshold parameters (sec:directions). -/
lemma ellipse : cutoff+cutoff^2 < ell^2 := by norm_num [cutoff,ell]

/-- Check the asymmetric dimension margins at the chosen degree and field size (sec:directions). -/
lemma margins : Margin 262144 116654 249036 14 := by constructor <;> norm_num

variable (q : Fintype.card F = 2^18)
include q

omit [Field F] in
/-- The field size gives the required relative distance (sec:directions). -/
lemma relative : 2*ell ≤ sep F 14 := by norm_num [sep,ell,q]

/-- The low-discrepancy case leaves enough locator coefficients (sec:directions). -/
lemma enough {r c : F → F[X]}
    (h : gap (cells r) (rev (cells c)) < 2*cutoff) :
    #(bad r c) < (116654+1)*(249036+1) := by
  rw [bad_rate,q] at h
  have t : (#(bad r c):ℝ) < (116654+1)*(249036+1) := by
    norm_num [cutoff] at h
    linarith only [h]
  exact_mod_cast t

/-- Bound the exceptional rate on the shorter side of the locator (sec:directions). -/
lemma short_side {r s : F → F[X]} (h : #(exceptional r s) ≤ 116654) : rate r s ≤ ell := by
  rw [rate_eq,q]
  have i : (#(exceptional r s):ℝ) ≤ 116654 := by exact_mod_cast h
  norm_num [ell]
  linarith only [i]

#print axioms margins
#print axioms enough
end MIPStar.GapFormal.ScalePrice.Plane
