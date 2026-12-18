module

public import Connes.Block.Main

@[expose] public section
/-! Averaging over a finite frame gives the trace-orthogonal projection onto the
commutant, as in NORMALIZATION.md §6.1. This lets us sharpen the energy estimates. -/
namespace MIPStar.Connes.Block

open Matrix Microstate ConnesALT ConnesRound Finset
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ} [NeZero d] {B : Alg d}

omit [NeZero d] in
theorem conjBy_quad (x y v : M d) :
    ip x (conjBy v y) = ip v (xᴴ * v * y) := by
  rw [conjBy_apply, ip_mul_right, conjTranspose_conjTranspose, ip_left, Matrix.mul_assoc]

theorem ip_ext {x y : M d} (h : ∀ z, ip z x = ip z y) : x = y := by
  apply sub_eq_zero.mp
  apply (q_eq_zero _).mp
  rw [← ip_self, ip_sub, h, sub_self]

namespace Frame

variable (F : Frame B)

/-- Average all conjugates using the finite distribution. -/
def twirl (x : M d) : M d := ∑ i, F.w i • conjBy (F.u i) x

theorem twirl_mem {x : M d} (hx : x ∈ B) : F.twirl x ∈ B :=
  B.sum_mem (fun i _ => mem_smul (conjBy_mem (F.unit i).1 hx) _)

theorem twirl_pair (x y : M d) :
    ip x (F.twirl y) = ∑ i, F.w i * ip x (conjBy (F.u i) y) := by
  simp only [twirl, ip_sum, ip_smul]

theorem twirl_fixed {v : M d} (hv : v ∈ unitsOf B) (x : M d) :
    conjBy v (F.twirl x) = F.twirl x := by
  apply ip_ext
  intro y
  simp only [twirl, map_sum, map_smul, ← conjBy_comp, ip_sum, ip_smul, conjBy_quad]
  exact F.left_pair ((LinearMap.mulRight ℝ x).comp (LinearMap.mulLeft ℝ yᴴ)) hv

theorem twirl_comm (x : M d) {b : M d} (hb : b ∈ B) : F.twirl x * b = b * F.twirl x := by
  refine unit_ext B (LinearMap.mulLeft ℝ (F.twirl x))
    (LinearMap.mulRight ℝ (F.twirl x)) ?_ hb
  intro v hv
  have h := congrArg (· * v) (F.twirl_fixed hv x).symm
  simpa only [conjBy_apply, Matrix.mul_assoc, unit_L hv.2, mul_one] using! h

theorem twirl_orth (x : M d) {y : M d} (hy : ∀ b ∈ B, y*b = b*y) :
    ip y (F.twirl x) = ip y x := by
  have he (i) : ip y (conjBy (F.u i) x) = ip y x := by
    rw [conjBy_pair, conjBy_apply, conjTranspose_conjTranspose, Matrix.mul_assoc,
      hy _ (F.unit i).1, ← Matrix.mul_assoc, unit_L (F.unit i).2, one_mul, ip_comm]
  rw [twirl_pair]
  simp only [he, ← Finset.sum_mul, F.total, one_mul]

/-- Normalized trace conditional expectation onto the commutant. -/
theorem twirl_eq (x : M d) :
    F.twirl x = E (StarSubalgebra.centralizer ℂ (B : Set (M d))) x := by
  let D := StarSubalgebra.centralizer ℂ (B : Set (M d))
  have hm : F.twirl x ∈ D :=
    (StarSubalgebra.mem_centralizer_iff ℂ).mpr
      fun _ h => ⟨(F.twirl_comm x h).symm,(F.twirl_comm x (B.star_mem' h)).symm⟩
  have ht := D.sub_mem hm (E_mem D x)
  apply sub_eq_zero.mp
  apply (q_eq_zero _).mp
  rw [← ip_self,ip_sub, E_pair D ht, F.twirl_orth x]
  · rw [sub_self]
  · intro b hb
    exact (((StarSubalgebra.mem_centralizer_iff ℂ).mp ht b hb).1).symm

end Frame

#print axioms Frame.twirl_eq

end
end MIPStar.Connes.Block
