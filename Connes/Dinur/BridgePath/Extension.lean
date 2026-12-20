import Connes.Dinur.BridgePath.Caps

/-! Extension from the sampled masks to uniform independent masks. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgePath
open MIPStar.Connes.Dinur.Bridge MIPStar.Connes.Dinur.BridgeJoin
open Matrix Finset
open scoped MatrixOrder Kronecker ComplexOrder
set_option maxHeartbeats 1000000

variable {L R J U V A B ι κ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype A] [Fintype B]

namespace Board
variable (S : Board L A B ι κ)

/-- Cancel a on the left of the chord. d and D act first on the two
vectors. No exchange of the order of two local measurements is made. -/
theorem untwist (x : ι × κ → ℂ) (m : Mask A B) :
    S.endpoint x m = chord (((1 : Op ι) ⊗ₖ obs S.col2 m.d') *ᵥ x)
      (joint S.row1 S.col1 m.a (fun b => m.twist ^^ m.a' b) *ᵥ
        ((obs S.row2 m.d ⊗ₖ (1 : Op κ)) *ᵥ x)) := by
  have h := kron_unit (obs_unit S.row1 m.a) (show (1 : Op κ)ᴴ * 1 = 1 by simp)
  rw [endpoint, ← chord_unit h]
  simp only [mulVec_mulVec, start, finish, joint, ← mul_kronecker_mul,
    obs_square, Matrix.one_mul, Matrix.mul_one, obs_twist]

variable [Fintype U] [AddGroup U] [AddGroup V]

/-- Mean squared endpoint chord for the specified u law and an independent
uniform w. With unif as last argument this is the full cube mean. -/
def cubeMean (C : Grid L U V A B) (H : Twist U) (x : ι × κ → ℂ) (p : U → ℝ) : ℝ :=
  ∑ w, unif w * (∑ u, p u * (S.endpoint x (C.cube H u w))^2)

theorem cubeMean_nn (C : Grid L U V A B) (H : Twist U) (x : ι × κ → ℂ) :
    0 ≤ S.cubeMean C H x unif :=
  sum_nonneg fun w _ => mul_nonneg (unif_nn w)
    (sum_nonneg fun u _ => mul_nonneg (unif_nn u) (sq_nonneg _))

variable [Fintype J] [Nonempty J] {D : Source J U}

/-- Compare the two distributions using the joint spectral measurement of
row 1 and column 1. The input vectors depend on w and are fixed across u. -/
theorem extension (C : Grid L U V A B) (H : Twist U) (x : ι × κ → ℂ) {d : ℕ}
    (hd : D.Good d) :
    (1-Source.beta J d) * S.cubeMean C H x unif ≤ S.cubeMean C H x D.p := by
  unfold cubeMean
  rw [Finset.mul_sum]
  refine sum_le_sum fun w _ => ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (unif_nn w)
  simp only [untwist]
  exact compare_chord
    (((1 : Op ι) ⊗ₖ obs S.col2 (fun b => (C.d' b).bit w)) *ᵥ x)
    ((obs S.row2 (fun a => (C.d a).bit w) ⊗ₖ (1 : Op κ)) *ᵥ x)
    S.row1 S.col1 D.p unif (fun u a => (C.a a).bit u)
    (fun u b => H.bit u w ^^ (C.a' b).bit u) (1-Source.beta J d)
    (fun a b => D.dominates hd ((C.a a).add.xor ((H.left w).xor (C.a' b).add)))

end Board

variable [Fintype L] [Fintype R] [Fintype J] [Fintype U] [Fintype V]
  [AddGroup U] [AddGroup V] {ν : Law L R} {D : Source J U} {H : Twist U}

namespace Geometry
variable (G : Geometry ν D H V) {C : Grid L U V A B} {S : Board L A B ι κ}

/-- The sampled endpoint is independent of the residual label once u,w
are given. It has the law required for the comparison with the cube. -/
theorem sampled_sq (C : Grid L U V A B) (S : Board L A B ι κ) (x : ι × κ → ℂ) :
    S.sampled ν (G.sample C) x ^ 2 = S.cubeMean C H x D.p := by
  rw [Board.sampled, rms_sq ν.nn]
  exact G.law (fun u w => S.endpoint x (C.cube H u w) ^ 2)

variable [Nonempty J] {d : ℕ} {T : Tests L A B}
  {x : ι × κ → ℂ} {y : L → ι × κ → ℂ} {a e₂ e₃ m₂ m₃ : ℝ}

/-- The complete character-square endpoint estimate on both paths. -/
theorem uniform_paths (hd : D.Good d) (pass : Agrees (G.sample C) T)
    (cost : Costs S x y T a e₂ e₃ m₂ m₃) :
    (1-Source.beta J d) * S.cubeMean C H x unif ≤ chordPrice a e₂ e₃ m₂ m₃ ^ 2 ∧
    (1-Source.beta J d) * S.swap.cubeMean C.swap H x unif ≤ chordPrice a e₂ e₃ m₂ m₃ ^ 2 := by
  have h := both_paths (G.caps pass) cost
  constructor
  · refine (S.extension C H x hd).trans ?_
    rw [← G.sampled_sq]
    exact pow_le_pow_left₀ (rms_nonneg _ _) h.1 2
  · refine (S.swap.extension C.swap H x hd).trans ?_
    rw [← G.sampled_sq]
    exact pow_le_pow_left₀ (rms_nonneg _ _) h.2 2

end Geometry
#print axioms Board.extension
#print axioms Geometry.uniform_paths
end MIPStar.Connes.Dinur.BridgePath
