import Connes.Phase3Obstruction.Positive

/-!
Combine the four conjugation differences before applying Cauchy.
The forward and inverse errors are disjoint terms of the same
positive price.
-/
namespace MIPStar.Connes.Phase3Obstruction.Positive
open AltPort Crown Crown.Grid Weighted FiveSharp Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 750000
set_option maxRecDepth 12000
noncomputable section
variable {d : ℕ} {X : CMatrix d}

theorem sumPair {A B : CMatrix d} {a b : ℝ} (u : hsNorm A ^ 2 ≤ a)
    (v : hsNorm B ^ 2 ≤ b) : hsNorm (A+B)^2 ≤ 2*(a+b) := by
  have m := pow_le_pow_left₀ (hsNorm_nonneg _) (hsNorm_add_le A B) 2
  linarith only [u,v,m,sq_nonneg (hsNorm A-hsNorm B)]

theorem fourTerms {A B C D : CMatrix d} {a b c t : ℝ} (ha : hsNorm A ^ 2 ≤ 2*a)
    (hb : hsNorm B ^ 2 ≤ 2*b) (hc : hsNorm C ^ 2 ≤ 2*c) (hd : hsNorm D ^ 2 ≤ 2*t) :
    hsNorm (A+C+(B+D))^2 ≤ 8*(a+(b+(c+t))) := by
  exact (sumPair (sumPair ha hc) (sumPair hb hd)).trans_eq (by ring)

def err (X : CMatrix d) (p : Test d) := act p.1 X - act p.2 X

def four (B : Base d) (a b : Fin 5) (i j k n : F) (X : CMatrix d) :=
  let E := fun t => err X (shiftTest B (a,b,t,n,i,j,k))
  E 0 + E 2 + (E 1 + E 3)

theorem fourCost (B : Base d) (a b : Fin 5) (i j k n : F) (hp : 0 ≤ X) (hu : X ≤ 1) :
    hsNorm (four B a b i j k n X)^2 ≤ 8 * lane B a b i j k n X := by
  let p := fun t => shiftTest B (a,b,t,n,i,j,k)
  have h (t : Fin 4) : hsNorm (err X (p t))^2 ≤ 2*probe (p t) X :=
    conjugation (p t).1 (p t).2 hp hu
  rw [lane,LinearMap.sum_apply]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,sum_empty,add_zero]
  exact fourTerms (h 0) (h 1) (h 2) (h 3)

theorem meanOfFour (B : Base d) (a b : Fin 5) (i j k : F) (hp : 0 ≤ X) (hu : X ≤ 1) :
    hsNorm (avg (fun n => four B a b i j k n X))^2 ≤
      8*avg (fun n => lane B a b i j k n X) := by
  let m := fun n => 8*lane B a b i j k n X
  have p (n) : 0 ≤ m n := mul_nonneg (by norm_num) (lane_pos B hp a b i j k n)
  have h (n) : hsNorm (four B a b i j k n X) ≤ Real.sqrt (m n) :=
    Real.le_sqrt_of_sq_le (fourCost B a b i j k n hp hu)
  apply (pow_le_pow_left₀ (hsNorm_nonneg _) ((hs_avg _).trans ((avg_mono h).trans
    (mean_root p))) 2).trans_eq
  rw [Real.sq_sqrt (mean_pos p)]
  exact avg_mul _ _

#print axioms meanOfFour
end
end MIPStar.Connes.Phase3Obstruction.Positive
