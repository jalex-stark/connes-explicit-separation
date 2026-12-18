module

public import Connes.Orbit.Support

@[expose] public section
/-!
# The exact contribution of both omitted corners

For a self-adjoint clipped statistic the two diagonal terms of the
commutator square both equal the same second moment. Its cross term
is already supported on the corresponding pinched corner. This gives
an exact pairing formula before any estimates are introduced.
-/
namespace MIPStar.Connes.Inset

open Matrix Microstate ConnesALT ConnesRound Block
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ} [NeZero d] {A B : Alg d}

variable (Q : Resolution B) (x : Q.I → M d) {v : M d}

omit [NeZero d] in
theorem cross (hv : Preserves Q v) (k : Q.I) :
    Block.ip (v*Q.p k*x k) (x k*(v*Q.p k)) =
      Block.ip (v*pinch Q x*Q.p k) (pinch Q x*v*Q.p k) := by
  let a := v*Q.p k*x k
  let b := x k*(v*Q.p k)
  have ha : Q.p k*a = a := by
    unfold a
    rw [←Matrix.mul_assoc,←Matrix.mul_assoc,←hv.comm,Matrix.mul_assoc v,Q.idem]
  have hb : b*Q.p k = b := by
    unfold b
    rw [Matrix.mul_assoc,Matrix.mul_assoc,Q.idem]
  have h₁ : a*Q.p k = v*pinch Q x*Q.p k := by
    unfold a
    rw [Matrix.mul_assoc v (pinch Q x),pinch_R]
    simp only [Matrix.mul_assoc]
  have h₂ : Q.p k*b = pinch Q x*v*Q.p k := by
    unfold b
    rw [Matrix.mul_assoc (pinch Q x),hv.comm,← Matrix.mul_assoc (pinch Q x),pinch_R]
    simp only [Matrix.mul_assoc]
  change Block.ip a b = _
  calc
    _ = Block.ip (a*Q.p k) b := by rw [ip_right a (Q.p k) b,Q.adj,hb]
    _ = Block.ip (a*Q.p k) (Q.p k*b) := by rw [ip_mul_left (a*Q.p k) (Q.p k) b,Q.adj,←Matrix.mul_assoc,ha]
    _ = _ := by rw [h₁,h₂]

omit [NeZero d] in
theorem corner (hv : Preserves Q v) (ha : ∀ k, (x k)ᴴ = x k) (k : Q.I) :
    q (bracket (v*Q.p k) (x k)) = 2*q (x k*Q.p k) -
      2*Block.ip (v*pinch Q x*Q.p k) (pinch Q x*v*Q.p k) := by
  have h₁ : q (v*Q.p k*x k) = q (x k*Q.p k) := by
    rw [Matrix.mul_assoc,q_unit_left hv.unit,←q_adj (Q.p k*x k),conjTranspose_mul,ha,Q.adj]
  have h₂ : q (x k*(v*Q.p k)) = q (x k*Q.p k) := by
    rw [hv.comm,←Matrix.mul_assoc,q_unit_right hv.unit]
  rw [bracket,q_expand,←Block.ip,h₁,h₂,cross Q x hv]
  ring

omit [NeZero d] in
theorem sum_pair (a b : M d) :
    (∑ k, Block.ip (a*Q.p k) (b*Q.p k)) = Block.ip a b := by
  simp only [ip_right,Q.adj,Matrix.mul_assoc,Q.idem,←ip_sum,← Finset.mul_sum,Q.total,mul_one]

omit [NeZero d] in
theorem identity (hv : Preserves Q v) (ha : ∀ k, (x k)ᴴ = x k) :
    (∑ k, q (bracket (v*Q.p k) (x k))) =
      2*(∑ k, q (x k*Q.p k)) - 2*Block.ip (pinch Q x) (conjBy v (pinch Q x)) := by
  simp only [corner Q x hv ha,Finset.sum_sub_distrib,← Finset.mul_sum,sum_pair]
  rw [ip_comm (v * _),ip_right,conjBy_apply]

end
end MIPStar.Connes.Inset
