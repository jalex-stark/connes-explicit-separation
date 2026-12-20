import Connes.Dinur.BridgeWalsh.Norm
import Connes.Dinur.BridgePath.Extension
import Connes.Dinur.BridgePath.Walsh

/-! Joint outcomes and old-data projections of an arbitrary pair of actual PVMs. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgeWalsh
open MIPStar.Connes.Dinur.Bridge MIPStar.Connes.Dinur.BridgeJoin MIPStar.Connes.Dinur.BridgePath
open Matrix Finset
open scoped MatrixOrder Kronecker ComplexOrder

variable {A B U ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype A] [Fintype B]

def product (P : Projectors A ι) (Q : Projectors B κ) : Projectors (A × B) (ι × κ) where
  E o := P.E o.1 ⊗ₖ Q.E o.2
  pos o := ((P.pos _).posSemidef.kronecker (Q.pos _).posSemidef).nonneg
  sum := by
    rw [← one_kronecker_one, ← P.sum, ← Q.sum]
    ext i j
    simp only [Fintype.sum_prod_type, Matrix.sum_apply, kroneckerMap_apply,
      Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  proj o := by rw [← mul_kronecker_mul, P.proj, Q.proj]

def select (P : Projectors A ι) (f : A → Bool) : Op ι := ∑ a, if f a then P.E a else 0

lemma select_star (P : Projectors A ι) (f : A → Bool) : (select P f)ᴴ = select P f := by
  rw [select, conjTranspose_sum]
  exact sum_congr rfl fun a _ => by split <;> simp [proj_star]

lemma select_apply (P : Projectors A ι) (f : A → Bool) (a : A) :
    select P f * P.E a = if f a then P.E a else 0 := by
  rw [select, Matrix.sum_mul, sum_eq_single a]
  · split <;> simp [P.proj]
  · intro b _ hb
    split <;> simp [proj_orthogonal P b a hb]
  · simp

lemma select_proj (P : Projectors A ι) (f : A → Bool) :
    select P f * select P f = select P f := by
  change select P f * (∑ a, if f a then P.E a else 0) = ∑ a, if f a then P.E a else 0
  rw [Matrix.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  split
  · exact (select_apply P f a).trans (if_pos ‹_›)
  · exact Matrix.mul_zero _

lemma proj_ext {X Y : Op ι} (P : Projectors A ι) (h : ∀ a, X * P.E a = Y * P.E a) : X = Y := by
  have he : X * (∑ a, P.E a) = Y * (∑ a, P.E a) := by
    rw [Matrix.mul_sum, Matrix.mul_sum]
    exact sum_congr rfl (fun i _ => h i)
  simpa only [P.sum, Matrix.mul_one] using he

lemma proj_sq (P : Projectors A ι) (Q : Projectors B κ) (o : A × B) (x : ι × κ → ℂ) :
    BridgeJoin.sq ((product P Q).E o *ᵥ x) = pair x (P.E o.1) (Q.E o.2) := by
  rw [sq_gram, gram, proj_star, (product P Q).proj]
  rfl

/-- One data cell. The full local answers can include other question strings
and arbitrary additional refinements. -/
structure Cell (U A B ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype A] [Fintype B] where
  row : Projectors A ι
  col : Projectors B κ
  s : A → U
  t : B → U

namespace Cell
variable (P : Cell U A B ι κ)

def outcomes := product P.row P.col

def win (f : A → B → Bool) : Op (ι × κ) := select P.outcomes (fun o => f o.1 o.2)

lemma win_star (f : A → B → Bool) : (P.win f)ᴴ = P.win f := select_star _ _
lemma win_proj (f : A → B → Bool) : P.win f * P.win f = P.win f := select_proj _ _

lemma win_sq (f : A → B → Bool) (x : ι × κ → ℂ) :
    BridgeJoin.sq (P.win f *ᵥ x) = event x P.row P.col f := by
  rw [sq_gram, gram, P.win_star, P.win_proj]
  simp only [ip, win, select, Fintype.sum_prod_type, sum_mulVec, dotProduct_sum, Complex.re_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
    split
    · rfl
    · simp

variable [AddGroup U] (H : Twist U)

def left (s : U) := obs P.row (fun a => H.bit s (P.s a))
def right (t : U) := obs P.col (fun b => H.bit t (P.t b))

def rot (s t : U) : Op (ι × κ) := P.left H s ⊗ₖ P.right H t

def phase : Op (ι × κ) := obs P.outcomes (fun o => H.bit (P.s o.1) (P.t o.2))

lemma left_unit (s : U) : (P.left H s)ᴴ * P.left H s = 1 := obs_unit _ _
lemma right_unit (t : U) : (P.right H t)ᴴ * P.right H t = 1 := obs_unit _ _

lemma rot_star (s t : U) : (P.rot H s t)ᴴ = P.rot H s t := by
  simp only [rot, left, right, conjTranspose_kronecker, obs_star]

lemma rot_unit (s t : U) : (P.rot H s t)ᴴ * P.rot H s t = 1 :=
  kron_unit (P.left_unit H s) (P.right_unit H t)

lemma phase_unit : (P.phase H)ᴴ * P.phase H = 1 := obs_unit _ _

lemma rot_apply (s t : U) (o : A × B) :
    P.rot H s t * P.outcomes.E o =
      (sgn (H.bit s (P.s o.1)) * sgn (H.bit t (P.t o.2))) • P.outcomes.E o := by
  change (obs _ _ ⊗ₖ obs _ _) * (P.row.E o.1 ⊗ₖ P.col.E o.2) =
    _ • (P.row.E o.1 ⊗ₖ P.col.E o.2)
  rw [← mul_kronecker_mul, obs_apply, obs_apply, smul_kronecker, kronecker_smul, smul_smul]

lemma apply_rot (s t : U) (o : A × B) :
    P.outcomes.E o * P.rot H s t =
      (sgn (H.bit s (P.s o.1)) * sgn (H.bit t (P.t o.2))) • P.outcomes.E o := by
  have he := congrArg Matrix.conjTranspose (P.rot_apply H s t o)
  simpa only [conjTranspose_mul, proj_star, P.rot_star, conjTranspose_smul, star_trivial] using he

lemma phase_apply (o : A × B) :
    P.phase H * P.outcomes.E o = sgn (H.bit (P.s o.1) (P.t o.2)) • P.outcomes.E o :=
  obs_apply _ _ _

end Cell
#print axioms Cell.win_sq
#print axioms Cell.rot_apply
end MIPStar.Connes.Dinur.BridgeWalsh
