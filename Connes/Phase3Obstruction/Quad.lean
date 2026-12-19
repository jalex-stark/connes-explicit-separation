import Connes.Phase3Obstruction.Distance

/-!
A quadrilateral in Hilbert space relates one step of a unitary
orbit to the displacement of three consecutive powers. Summing
this inequality improves the adjacent-pair estimate of HeatCircle.
-/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Crown.Grid Weighted Heat Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 650000
set_option maxRecDepth 12000
variable {d : ℕ}

theorem quad (A B C D : CMatrix d) :
    hsNorm (A-B)^2 + hsNorm (C-D)^2 ≤
      hsNorm (A-C)^2 + hsNorm (A-D)^2 + hsNorm (B-C)^2 + hsNorm (B-D)^2 := by
  have h := (metric d).pos ((A+B)-(C+D))
  simp only [← metric_self,Form.sub,Form.sub',Form.add,Form.add'] at h ⊢
  linarith only [h]

theorem quadPower (x : UnitaryMatrix d) (X : CMatrix d) (m : ℕ) :
    2*disp x X^2 ≤ disp (x^m) X^2 + 2*disp (x^(m+1)) X^2 + disp (x^(m+2)) X^2 := by
  have e (j : ℕ) : hsNorm (act (x^(j+1)) X - act x X) = disp (x^j) X := by
    rw [pow_succ',act_mul,← map_sub,act_norm]
    rfl
  have t : hsNorm (act (x^(m+2)) X - act (x^(m+1)) X) = disp x X := by
    rw [pow_succ,act_mul,← map_sub,act_norm]
    rfl
  have q := quad (act (x^(m+2)) X) (act (x^(m+1)) X) (act x X) X
  rw [t,e (m+1),e m] at q
  unfold disp at q ⊢
  linarith only [q]

theorem quad19 (x : UnitaryMatrix d) (X : CMatrix d) :
    35*disp x X^2 ≤ 4*∑ n : F, disp (x^n.val) X^2 := by
  let f (n : F) := disp (x^n.val) X^2
  have step : ∀ n : F, n ≠ 18 → (n+1).val = n.val+1 := by decide
  have prev : ∀ n : F, n ≠ 0 → n.val = (n-1).val+1 := by decide
  have a (n : F) : 2*disp x X^2 ≤ f (n-1) + 2*f n + f (n+1) +
      (if n = 18 then 2*disp x X^2 else 0) + (if n = 0 then disp x X^2 else 0) := by
    have p : ∀ i, 0 ≤ f i := fun _ => sq_nonneg _
    by_cases h : n = 18
    · rw [if_pos h,if_neg (by rw [h]; decide : n ≠ 0)]
      linarith only [p (n-1),p n,p (n+1)]
    rw [if_neg h]
    by_cases z : n = 0
    · have e : f (n+1) = disp x X^2 := by
        unfold f
        rw [z,zero_add,show (1:F).val = 1 by decide,pow_one]
      rw [if_pos z]
      linarith only [p (n-1),p n,e]
    rw [if_neg z,add_zero,add_zero]
    unfold f
    rw [step n h,prev n z]
    exact quadPower x X (n-1).val
  have s := sum_le_sum (s:=univ) (fun i _ => a i)
  have plus : (∑ i, f (i+1)) = ∑ i, f i := Equiv.sum_comp (Equiv.addRight 1) f
  have minus : (∑ i, f (i-1)) = ∑ i, f i := by
    simpa only [sub_eq_add_neg,Equiv.coe_addRight] using Equiv.sum_comp (Equiv.addRight (-1)) f
  rw [sum_const,card_univ,show Fintype.card F = 19 by decide,nsmul_eq_mul,Nat.cast_ofNat,
    sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,plus,minus] at s
  simp only [sum_ite_eq',mem_univ,if_true] at s
  change 35*disp x X^2 ≤ 4*∑ i, f i
  linarith only [s]

theorem quadLamps {L : Fin 5 → UnitaryMatrix d} {U : Fin 95 → UnitaryMatrix d}
    (eq : ∀ f : UnitaryMatrix d → ℝ, ∑ i, f (U i) = ∑ i, ∑ n : F, f (L i ^ n.val))
    (X : CMatrix d) : 35*totalFive L X ≤ 1520*cost U X := by
  have t := sum_le_sum (s:=univ) (fun i _ => quad19 (L i) X)
  rw [← mul_sum,← mul_sum,← eq (fun z => disp z X ^ 2),cost_sum U X] at t
  norm_num at t
  unfold totalFive
  linarith only [t]

#print axioms quadLamps
end MIPStar.Connes.Phase3Obstruction
