import Connes.Dinur.BridgePath.Walsh
import Connes.Dinur.BridgePath.Plane

/-! Dinur/paper/squaremeasure.tex. Joint spectral measurements for a binary
representation via its finite character projectors. -/
noncomputable section
namespace MIPStar.GapFormal.Square
open MIPStar.Connes.Dinur Bridge BridgePath Matrix Finset
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1000000

/-- A self-adjoint matrix representation of a binary mask space (sec:square). -/
structure Action (U ι : Type) [AddCommGroup U] [Fintype ι] [DecidableEq ι] where
  M : U → Op ι
  zero : M 0 = 1
  add : ∀ u v, M (u+v) = M u * M v
  star : ∀ u, (M u)ᴴ = M u

namespace Action
variable {U ι : Type} [AddCommGroup U] [Fintype ι] [DecidableEq ι] [Fintype U]
    (T : Action U ι) (H : Twist U)

/-- Fourier projector onto the reported character a (sec:square). -/
def E (a : U) : Op ι := ∑ u, (unif u * sgn (H.bit u a)) • T.M u

/-- Each real character sign squares to one (sec:square). -/
lemma sign_sq (p : Bool) : sgn p * sgn p = 1 := by cases p <;> simp [sgn]

/-- Each Fourier projection is self-adjoint (sec:square). -/
lemma self (a : U) : (T.E H a)ᴴ = T.E H a := by
  simp only [E,conjTranspose_sum,conjTranspose_smul,star_trivial,T.star]

/-- Each parity is sharp on the observed fine outcome (sec:square). -/
theorem eigen (v a : U) : T.M v * T.E H a = sgn (H.bit v a) • T.E H a := by
  simp only [E,Matrix.mul_sum,Matrix.mul_smul,← T.add,Finset.smul_sum]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addLeft v)]
  refine sum_congr rfl fun u _ => ?_
  simp only [Equiv.coe_addLeft,unif,smul_smul,H.left a v u,sgn_xor]
  congr 1
  rw [mul_left_comm, ← mul_assoc (sgn _),sign_sq,one_mul]

/-- Character orthogonality makes each spectral effect idempotent (sec:square). -/
lemma idempotent (a : U) : T.E H a * T.E H a = T.E H a := by
  calc
    _ = ∑ u, unif u • T.E H a := by
      conv_lhs => lhs; unfold E
      rw [Matrix.sum_mul]
      refine sum_congr rfl fun u _ => ?_
      rw [Matrix.smul_mul,T.eigen,smul_smul,mul_assoc,sign_sq,mul_one]
    _ = _ := by rw [← Finset.sum_smul,unif_total,one_smul]

/-- Summing the spectral projections gives the identity (sec:square). -/
lemma total (hinj : Function.Injective H.bit) : ∑ a, T.E H a = 1 := by
  classical
  have orth (u : U) : (∑ a, unif u * sgn (H.bit u a)) = if u = 0 then 1 else 0 := by
    simpa only [unif, H.zero_left,show sgn false = 1 from rfl,mul_one] using
      walsh_rows H hinj u 0
  unfold E
  rw [sum_comm]
  simp only [← Finset.sum_smul,orth,ite_smul,one_smul,zero_smul,sum_ite_eq',mem_univ,
    if_true,T.zero]

/-- The finite PVM used on each prompt (sec:square). -/
def measure (hinj : Function.Injective H.bit) : Projectors U ι where
  E := T.E H
  pos a := by
    have h := (Matrix.posSemidef_conjTranspose_mul_self (T.E H a)).nonneg
    rwa [T.self,T.idempotent] at h
  sum := T.total H hinj
  proj := T.idempotent H

#print axioms eigen
#print axioms measure
end Action
end MIPStar.GapFormal.Square
