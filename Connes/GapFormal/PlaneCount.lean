import Connes.GapFormal.PlaneEncode

/-! costprofile.tex, eq:asym. Count the coefficient records. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Plane
open Wire Finset Polynomial Polynomial.Bivariate
open scoped Classical Polynomial
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] {a b d m n : ℕ}


variable [Fintype F] {G : F[X][Y]} {r : F → F[X]}

/-- Count the projected records including the exceptional rows (eq:asym). -/
lemma record_card :
    Fintype.card (Record G n d) =
      Fintype.card F ^ ((n+d)*Fintype.card F+n*#(killed G)) := by
  simp only [Record,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,
    pow_add,pow_mul]

omit [Field F] in
/-- Count the two source arrays (eq:asym). -/
lemma domain_card :
    Fintype.card (Domain F n m d) =
      Fintype.card F ^ ((n+d)*(Fintype.card F-m)+n*(Fintype.card F-(m+d))) := by
  unfold Domain
  rw [Fintype.card_prod,table_card,table_card,pow_add]

/-- Compare the two dimensions by injectivity over the finite field (eq:asym). -/
lemma count (i : Function.Injective (encode G r n m d)) :
    (n+d)*(Fintype.card F-m)+n*(Fintype.card F-(m+d)) ≤
      (n+d)*Fintype.card F+n*#(killed G) := by
  have k := Fintype.card_le_of_injective _ i
  rw [domain_card,record_card] at k
  by_contra! t
  exact (pow_lt_pow_right₀ (Fintype.one_lt_card_iff_nontrivial.mpr inferInstance) t).not_ge k

/-- Rearrange the dimension comparison using the bound on killed rows (eq:asym). -/
lemma simplify_count {q k : ℕ} (h : m+d < q) (e : k+m ≤ b)
    (z : (n+d)*(q-m)+n*(q-(m+d)) ≤ (n+d)*q+n*k) :
    n*q ≤ n*b + n*m + d*(n+m) := by
  have u : q-m+m = q := by omega
  have v : q-(m+d)+(m+d) = q := by omega
  linarith only [z,congrArg (fun t => (n+d)*t) u,congrArg (fun t => n*t) v,
    Nat.mul_le_mul_left n e]

#print axioms count
#print axioms simplify_count
end MIPStar.GapFormal.ScalePrice.Plane
