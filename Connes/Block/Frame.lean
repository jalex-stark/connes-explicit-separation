module

public import Connes.Block.Purity
public import Connes.Block.Correction

@[expose] public section
/-! Finite second moments on a unital matrix star subalgebra. The covariance
restricted to the algebra is multiplication by one central element. Its eigenvalues
replace the factors bᵢ/(d aᵢ) of NORMALIZATION.md §6.1 up to a common constant. -/
namespace MIPStar.Connes.Block

open Matrix Microstate ConnesALT ConnesRound Finset
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ} [NeZero d]

/-- A finite distribution invariant to second order under left and right translation. -/
structure Frame (A : Alg d) where
  J : Type
  [fin : Fintype J]
  w : J → ℝ
  u : J → M d
  pos : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1
  unit : ∀ i, u i ∈ unitsOf A
  left : ∀ v ∈ unitsOf A,
    cov w (fun i => vec d (v*u i)) = cov w (fun i => vec d (u i))
  right : ∀ v ∈ unitsOf A,
    cov w (fun i => vec d (u i*v)) = cov w (fun i => vec d (u i))

attribute [instance] Frame.fin

omit [NeZero d] in
theorem ip_unit_left {v : M d} (hv : v ∈ unitary (M d)) (a b : M d) :
    ip (v*a) (v*b) = ip a b := by
  rw [ip_left, ← Matrix.mul_assoc, unit_L hv, one_mul]

omit [NeZero d] in
theorem ip_unit_right {v : M d} (hv : v ∈ unitary (M d)) (a b : M d) :
    ip (a*v) (b*v) = ip a b := by
  rw [ip_right, Matrix.mul_assoc, unit_R hv, mul_one]

/-- Obtain a finite frame from compactness of the unitary group. -/
theorem exists_frame (A : Alg d) : Nonempty (Frame A) := by
  have hcont : Continuous (vec d) := (vec d).toLinearMap.continuous_of_finiteDimensional
  obtain ⟨J,hi,w,z,hp,ht,hz,h⟩ := invariant_cov ((compact_units A).image hcont)
    ⟨vec d 1, 1, units_one A, rfl⟩
  choose u hu he using hz
  have eq : z = fun i => vec d (u i) := funext (fun i => (he i).symm)
  subst z
  refine ⟨⟨J,w,u,hp,ht,hu,?_,?_⟩⟩
  · intro v hv
    exact h _ (fun i => ⟨v*u i,units_mul hv (hu i),rfl⟩)
      (fun i j => ip_unit_left hv.2 _ _)
  · intro v hv
    exact h _ (fun i => ⟨u i*v,units_mul (hu i) hv,rfl⟩)
      (fun i j => ip_unit_right hv.2 _ _)

namespace Frame

variable {A : Alg d} (F : Frame A)

/-- Matrix form of the real second-moment operator. -/
def P : M d →ₗ[ℝ] M d :=
  (vec d).symm.toLinearMap.comp
    ((cov F.w (fun i => vec d (F.u i))).toLinearMap.comp (vec d).toLinearMap)

theorem expansion (x : M d) :
    F.P x = ∑ i, F.w i • (ip (F.u i) x • F.u i) := by
  change (vec d).symm (cov F.w (fun i => vec d (F.u i)) (vec d x)) = _
  simp only [cov_apply, vec_inner, map_sum, map_smul, LinearEquiv.symm_apply_apply]

theorem P_mem (x : M d) : F.P x ∈ A := by
  rw [F.expansion]
  exact A.sum_mem fun i _ => mem_smul (mem_smul (F.unit i).1 _) _

theorem P_pair (x y : M d) : ip y (F.P x) =
    ∑ i, F.w i * (ip (F.u i) x * ip (F.u i) y) := by
  rw [expansion, ip_sum]
  exact sum_congr rfl fun i _ => by rw [ip_smul, ip_smul, ip_comm y]

theorem P_symm (x y : M d) : ip y (F.P x) = ip x (F.P y) := by
  rw [P_pair, P_pair]
  exact sum_congr rfl fun i _ => by rw [mul_comm (ip (F.u i) x)]

theorem P_E (x : M d) : F.P (E A x) = F.P x := by
  rw [expansion, expansion]
  exact sum_congr rfl fun i _ => by rw [E_pair A (F.unit i).1]

theorem P_unit_left {v : M d} (hv : v ∈ unitsOf A) : F.P v = v * F.P 1 := by
  change (vec d).symm (cov F.w (fun i => vec d (F.u i)) (vec d v)) = _
  rw [← F.left v hv, cov_apply, F.expansion, map_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  have he : ip (v * F.u i) v = ip (F.u i) 1 := by rw [ip_left,unit_L hv.2]
  rw [vec_inner, he, map_smul, map_smul, LinearEquiv.symm_apply_apply,
    mul_smul_comm, mul_smul_comm]

theorem P_unit_right {v : M d} (hv : v ∈ unitsOf A) : F.P v = F.P 1 * v := by
  change (vec d).symm (cov F.w (fun i => vec d (F.u i)) (vec d v)) = _
  rw [← F.right v hv, cov_apply, F.expansion, map_sum, Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  have he : ip (F.u i * v) v = ip (F.u i) 1 := by rw [ip_right,unit_R hv.2]
  rw [vec_inner, he, map_smul, map_smul, LinearEquiv.symm_apply_apply,
    smul_mul_assoc, smul_mul_assoc]

theorem P_left {x : M d} (hx : x ∈ A) : F.P x = x * F.P 1 :=
  unit_ext A F.P (LinearMap.mulRight ℝ (F.P 1)) (fun _ hu => F.P_unit_left hu) hx

theorem P_right {x : M d} (hx : x ∈ A) : F.P x = F.P 1 * x :=
  unit_ext A F.P (LinearMap.mulLeft ℝ (F.P 1)) (fun _ hu => F.P_unit_right hu) hx

theorem P_central (x : M d) (hx : x ∈ A) : F.P 1 * x = x * F.P 1 :=
  (F.P_right hx).symm.trans (F.P_left hx)

theorem P_adj : IsSelfAdjoint (F.P 1) := by
  have h (x : M d) (hx : x ∈ A) : ip x (F.P 1) = ip x (F.P 1)ᴴ := by
    rw [F.P_symm, ip_comm, F.P_left hx, ip_right, one_mul]
  have hm := A.sub_mem (F.P_mem 1) (mem_adj (F.P_mem 1))
  have e : F.P 1 - (F.P 1)ᴴ = 0 := by
    apply (q_eq_zero _).mp
    rw [← ip_self, ip_sub, h _ hm, sub_self]
  exact (sub_eq_zero.mp e).symm

/-- Left invariance of the moment of an arbitrary real quadratic form. -/
theorem left_pair (T : M d →ₗ[ℝ] M d) {v : M d} (hv : v ∈ unitsOf A) :
    ∑ i, F.w i * ip (v * F.u i) (T (v * F.u i)) =
    ∑ i, F.w i * ip (F.u i) (T (F.u i)) := by
  let L := ((vec d).toLinearMap.comp (T.comp (vec d).symm.toLinearMap)).toContinuousLinearMap
  have h := congrArg (fun U => pPair U L) (F.left v hv)
  simp only [pPair_cov] at h
  exact h

end Frame

#print axioms exists_frame
#print axioms Frame.P_adj
#print axioms Frame.left_pair

end
end MIPStar.Connes.Block
