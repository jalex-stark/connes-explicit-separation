import Connes.GapFormal.PlaneMultiply
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! costprofile.tex, eq:asym. Cancellation and effective bidegrees. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Plane
open Wire Finset Polynomial Polynomial.Bivariate
open scoped Classical Polynomial
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] {a b d m n : ℕ}


variable {P J G : F[X][Y]}

/-- Cancel the common polynomial factor of the locator and interpolant (eq:asym). -/
lemma split (U H : F[X][Y]) (h : U ≠ 0) :
    ∃ G P J : F[X][Y], G ≠ 0 ∧ P ≠ 0 ∧ IsRelPrime P J ∧ U = G*P ∧ H = G*J := by
  letI := UniqueFactorizationMonoid.toGCDMonoid F[X][Y]
  obtain ⟨p,j,u,v,k⟩ := extract_gcd U H
  have n : gcd U H * p ≠ 0 := u ▸ h
  exact ⟨gcd U H,p,j,left_ne_zero_of_mul n,right_ne_zero_of_mul n,
    gcd_isUnit_iff_isRelPrime.mp k,u,v⟩

/-- Relative primality survives swapping the variables (eq:asym). -/
lemma flip_prime (h : IsRelPrime P J) : IsRelPrime (swap P) (swap J) := by
  intro z hz hy
  have i := map_dvd swap hz
  have j := map_dvd swap hy
  rw [swap_twice] at i j
  simpa only [swap_twice] using (h i j).map swap

/-- Effective first degree after allowing for the answer degree (eq:asym). -/
def width (P J : F[X][Y]) (d : ℕ) := max (dx P) (dx J-d)
/-- Effective second degree after allowing for the answer degree (eq:asym). -/
def height (P J : F[X][Y]) (d : ℕ) := max (dy P) (dy J-d)

/-- The width after swapping equals the original height (eq:asym). -/
lemma flip_width : width (swap P) (swap J) d = height P J d := by
  rw [width,dx_swap,dx_swap,height]

/-- The height after swapping equals the original width (eq:asym). -/
lemma flip_height : height (swap P) (swap J) d = width P J d := rfl

/-- The first degrees add under nonzero multiplication (eq:asym). -/
lemma dx_product (p : G ≠ 0) (q : P ≠ 0) : dx (G*P) = dx G + dx P := by
  rw [dx,map_mul,natDegree_mul (map_ne_zero_iff _ swap.injective |>.mpr p)
    (map_ne_zero_iff _ swap.injective |>.mpr q)]
  rfl

#print axioms split
#print axioms flip_prime
end MIPStar.GapFormal.ScalePrice.Plane
