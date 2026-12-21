import Connes.Phase3Wing.LanternSite

/-! The peak, active, translating and separating columns may overlap,
except that neither translation nor separation uses the active column. -/
namespace MIPStar.Connes.Phase3Wing.Lantern
open Square Matrix AltPort Phase3Small Finset
open Wide (lo hi)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε A B C α β δ : ℝ} {g : Snap T ε}
    (r : Gauge g A B C) (p : Sector.Peak r.ρ)

def wt (a b c d e f : ℕ) (x j m s : J) (i k : J) : ℕ :=
  a + (if i=0 then b else 0) +
  (if i=0 then if k=x then c else 0 else 0) +
  (if i=0 then if k=j then d else 0 else 0) +
  (if i=0 then if k=m then e else 0 else 0) +
  (if i=0 then if k=s then f else 0 else 0)

def Limit (a b c d e f N : ℕ) :=
  ∀ x j m s : J, m ≠ j → s ≠ j → (∑ k, ∑ i, (wt a b c d e f x j m s i k)^2) ≤ N^2

def coeff (a b c d e f : ℕ) (x j m s : J) :=
  a * center r + b * top r + c * tip r x + d * tip r j + e * tip r m + f * tip r s

theorem weight (a b c d e f : ℕ) (x j m s : J) :
    (∑ k, ∑ i, (wt a b c d e f x j m s i k : ℝ)*r.ρ i k) = 2 * coeff r a b c d e f x j m s := by
  simp only [wt,Nat.cast_add,Nat.cast_ite,Nat.cast_zero,add_mul,ite_mul,
    zero_mul,Finset.sum_add_distrib,← Finset.mul_sum]
  simp [coeff,center,top,tip,massCost,colCost,rowCost,← Finset.mul_sum,Finset.sum_ite_eq']
  ring

theorem estimate {a b c d e f N : ℕ} (q : Limit a b c d e f N)
    (x j m s : J) (hm : m ≠ j) (hs : s ≠ j) (ha : 0 ≤ α) (h : energy r.ρ ≤ 4*α^2) :
    coeff r a b c d e f x j m s ≤ N*α := by
  have hw : energy (fun i k => (wt a b c d e f x j m s i k : ℝ)) ≤ (N:ℝ)^2 := by
    change (∑ k, ∑ i, (wt a b c d e f x j m s i k : ℝ)^2) ≤ (N:ℝ)^2
    exact_mod_cast q x j m s hm hs
  have u := (cauchy h _).trans (mul_le_mul_of_nonneg_right hw (by positivity))
  rw [weight] at u
  nlinarith only [u,show 0 ≤ (N:ℝ)*α by positivity]

#print axioms weight
end
end MIPStar.Connes.Phase3Wing.Lantern
