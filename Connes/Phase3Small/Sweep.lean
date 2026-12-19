import Connes.Phase3Small.Fletch

/-! Reverse a single corner of the commutator. The diagonal blocks
of the correction term are adjoints of those in a bit comparison.
This avoids paying separately for left and right motion of the same
projection. -/
namespace MIPStar.Connes.Phase3Small.Sweep
open Square Matrix AltPort
open Mux (Meter)
noncomputable section
variable {d k : ℕ} (p q : Meter Bool d)

theorem adj (X : Rect d k) : size Xᴴ = size X :=
  rectHSNorm_conjTranspose _ _

theorem blocks (W Z : M d)
    (h : p.P true*W*p.P true = (p.P true*Z*p.P true)ᴴ)
    (i : p.P false*W*p.P false = (p.P false*Z*p.P false)ᴴ)
    (j : p.P true*W*p.P false = p.P true*Z*p.P false)
    (k : p.P false*W*p.P true = p.P false*Z*p.P true) :
    size W = size Z := by
  apply (sq_eq_sq₀ (rectHSNorm_nonneg _ _) (rectHSNorm_nonneg _ _)).mp
  rw [← Mux.mass p p W,← Mux.mass p p Z]
  simp only [Fintype.sum_bool,h,i,j,k,adj]

theorem correct (D : M d) (a : Dᴴ = D) :
    let P := p.P true
    let R := p.P false
    let Q := q.P true
    let U := R * D * P
    size (D * (R * Q * P) - R * Q * P * D - R * (D * Q - Q * D) * P) ≤ size U := by
  dsimp only
  refine le_trans (le_of_eq ?_) (bit_le q q (p.P false * D * p.P true) true)
  have idem (X : M d) : p.P true * (p.P true * X) = p.P true * X := by
    rw [← Matrix.mul_assoc,p.ok.idem]
  have h : p.P false = 1 - p.P true := Phase3Gap.complement p true
  apply blocks p
  all_goals
    simp only [conjTranspose_mul,conjTranspose_sub,p.ok.adj,q.ok.adj,a,
      h,
      Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_one,Matrix.one_mul,
      p.ok.idem,idem]
    <;> abel

#print axioms blocks
#print axioms correct
end
end MIPStar.Connes.Phase3Small.Sweep
