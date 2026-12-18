module

public import Connes.Weighted.Pointwise
public import Connes.Weighted.Tests

@[expose] public section
/-! Charge a shear comparison according to its exact weight in the
rational certificate. Normalization uses the kernel-checked total
weight. The entries of weight zero require no separate constraint. -/
namespace MIPStar.Connes.Accel

open ThomGame.Analysis Crown Weighted RootSOS RootSOS.Witness Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ} {X : CMatrix d}

/-- The squared residual on the specified test. -/
def probe (t : Test d) := price t.1 t.2

theorem probe_pos (t : Test d) (h : 0 ≤ X) : 0 ≤ probe t X := price_nonneg _ _ h

def coef (p : Site) : ℝ := cert.weight p.1 p.2 / 1211873520

theorem coef_pos (p : Site) : 0 ≤ coef p := by unfold coef; positivity

theorem coef_sum : ∑ p, coef p = 1 := by
  have h : cert.Rows := rowsChecked
  rw [show (∑ p, coef p) = (∑ p : Site, (cert.weight p.1 p.2:ℝ)) / 1211873520
    by rw [sum_div]; rfl, Fintype.sum_prod_type,h.price,totalChecked,Nat.cast_ofNat]
  norm_num

def toll (U : Fin 6 → UnitaryMatrix d) : CMatrix d →ₗ[ℝ] ℝ :=
  ∑ p : Site, coef p • probe (endpoints U p)

set_option maxRecDepth 4096 in
theorem toll_eq (U : Fin 6 → UnitaryMatrix d) (X : CMatrix d) :
    toll U X = ∑ p : Site, coef p * probe (endpoints U p) X := by
  simp only [toll,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]

theorem toll_pos (U : Fin 6 → UnitaryMatrix d) (hp : 0 ≤ X) : 0 ≤ toll U X := by
  rw [toll_eq]
  exact sum_nonneg fun p _ => mul_nonneg (coef_pos p) (probe_pos _ hp)

theorem toll_le (U : Fin 6 → UnitaryMatrix d) {b : ℝ}
    (h : ∀ p, probe (endpoints U p) X ≤ b) : toll U X ≤ b := by
  rw [toll_eq]
  exact (sum_le_sum (s:=univ) fun p _ =>
    mul_le_mul_of_nonneg_left (h p) (coef_pos p)).trans_eq (by rw [← sum_mul,coef_sum,one_mul])

private theorem weighted_cs {ι : Type*} [Fintype ι] (p q : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, p i = 1) :
    (∑ i, p i * Real.sqrt (q i)) ≤ Real.sqrt (∑ i, p i * q i) := by
  have u (i) : Real.sqrt (p i) * (Real.sqrt (p i) * Real.sqrt (q i)) =
      p i * Real.sqrt (q i) := by rw [← mul_assoc,Real.mul_self_sqrt (hp i)]
  have v := sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (p i))
    (fun i => Real.sqrt (p i) * Real.sqrt (q i))
  simp only [u,mul_pow,Real.sq_sqrt (hp _),Real.sq_sqrt (hq _),hs,one_mul] at v
  exact le_of_sq_le_sq (v.trans_eq (Real.sq_sqrt
    (sum_nonneg fun i _ => mul_nonneg (hp i) (hq i))).symm) (Real.sqrt_nonneg _)

theorem toll_root (U : Fin 6 → UnitaryMatrix d) (hp : 0 ≤ X) :
    (∑ p, coef p * Real.sqrt (probe (endpoints U p) X)) ≤ Real.sqrt (toll U X) := by
  rw [toll_eq]
  exact weighted_cs coef _ coef_pos (fun _ => probe_pos _ hp) coef_sum

#print axioms coef_sum
#print axioms toll_root
end
end MIPStar.Connes.Accel
