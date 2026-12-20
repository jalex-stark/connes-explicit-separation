import Connes.Dinur.BridgeJoin.Event

/-! Parity observables derived from a single finite PVM. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgePath
open MIPStar.Connes.Dinur.Bridge MIPStar.Connes.Dinur.BridgeJoin
open Matrix Finset
open scoped MatrixOrder Kronecker ComplexOrder

variable {A B ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype A] [Fintype B]

theorem proj_star (P : Projectors A ι) (a : A) : (P.E a)ᴴ = P.E a :=
  (P.pos a).posSemidef.isHermitian

/-- Pairwise zero products follow from positivity, idempotence and completeness. -/
theorem proj_orthogonal (P : Projectors A ι) (a b : A) (hne : a ≠ b) :
    P.E a * P.E b = 0 := by
  classical
  let D (i : A) := (P.E b)ᴴ * P.E i * P.E b
  have hn (i : A) : 0 ≤ D i := ((P.pos i).posSemidef.conjTranspose_mul_mul_same _).nonneg
  have total : ∑ i, D i = D b := by
    simp only [D, ← Matrix.sum_mul, ← Matrix.mul_sum, P.sum, Matrix.mul_one, proj_star,
      P.proj]
  have rest : ∑ i ∈ univ.erase b, D i = 0 := by
    apply add_right_cancel (b := D b)
    rw [sum_erase_add _ _ (mem_univ _), total, zero_add]
  have ha : D a = 0 := (sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp rest a
    (mem_erase.mpr ⟨hne, mem_univ _⟩)
  apply Matrix.conjTranspose_mul_self_eq_zero.mp
  rw [conjTranspose_mul, proj_star P a, Matrix.mul_assoc, ← Matrix.mul_assoc (P.E a),
    P.proj, ← Matrix.mul_assoc]
  exact ha

/-- Boolean parity true denotes the negative sign. -/
def sgn (b : Bool) : ℝ := if b then -1 else 1

theorem sgn_xor (a b : Bool) : sgn (a ^^ b) = sgn a * sgn b := by
  cases a <;> cases b <;> simp [sgn]

def obs (P : Projectors A ι) (f : A → Bool) : Op ι :=
  ∑ a, sgn (f a) • P.E a

theorem obs_star (P : Projectors A ι) (f : A → Bool) : (obs P f)ᴴ = obs P f := by
  simp only [obs, conjTranspose_sum, conjTranspose_smul, star_trivial, proj_star]

theorem obs_apply (P : Projectors A ι) (f : A → Bool) (a : A) :
    obs P f * P.E a = sgn (f a) • P.E a := by
  rw [obs, Matrix.sum_mul, Finset.sum_eq_single a]
  · rw [Matrix.smul_mul, P.proj]
  · intro b _ hb
    rw [Matrix.smul_mul, proj_orthogonal P b a hb, smul_zero]
  · simp

theorem obs_mul (P : Projectors A ι) (f g : A → Bool) :
    obs P f * obs P g = obs P (fun a => f a ^^ g a) := by
  change obs P f * (∑ a, sgn (g a) • P.E a) = ∑ a, sgn (f a ^^ g a) • P.E a
  rw [Matrix.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_smul, obs_apply, smul_smul, mul_comm, sgn_xor]

theorem obs_const (P : Projectors A ι) (b : Bool) :
    obs P (fun _ => b) = sgn b • (1 : Op ι) := by
  rw [obs, ← Finset.smul_sum, P.sum]

theorem obs_twist (P : Projectors A ι) (b : Bool) (f : A → Bool) :
    obs P (fun a => b ^^ f a) = sgn b • obs P f := by
  rw [← obs_mul P (fun _ => b) f, obs_const, Matrix.smul_mul, Matrix.one_mul]

theorem obs_square (P : Projectors A ι) (f : A → Bool) : obs P f * obs P f = 1 := by
  rw [obs_mul]
  simp only [Bool.xor_self, obs_const, sgn, Bool.false_eq_true, if_false, one_smul]

theorem obs_comm (P : Projectors A ι) (f g : A → Bool) :
    obs P f * obs P g = obs P g * obs P f := by
  rw [obs_mul, obs_mul]
  exact congrArg (obs P) (funext fun a => Bool.xor_comm _ _)

theorem obs_unit (P : Projectors A ι) (f : A → Bool) :
    (obs P f)ᴴ * obs P f = 1 := by rw [obs_star, obs_square]

theorem kron_unit {X : Op ι} {Y : Op κ} (hx : Xᴴ * X = 1) (hy : Yᴴ * Y = 1) :
    (X ⊗ₖ Y)ᴴ * (X ⊗ₖ Y) = 1 := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, hx, hy, one_kronecker_one]

theorem unit_mul {X Y : Op ι} (hx : Xᴴ * X = 1) (hy : Yᴴ * Y = 1) :
    (X * Y)ᴴ * (X * Y) = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Xᴴ X, hx, Matrix.one_mul, hy]

#print axioms proj_orthogonal
#print axioms obs_mul
end MIPStar.Connes.Dinur.BridgePath
