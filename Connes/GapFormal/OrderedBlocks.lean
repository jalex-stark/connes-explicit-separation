import Connes.GapFormal.TraceOrder

/-! Dinur/paper/costcoherent.tex eq:coherent. Polar coordinates for
arbitrary rectangular matrices. Use a contraction, so no padding or
extension of an isometry is required on the zero eigenspace. -/
noncomputable section
namespace MIPStar.GapFormal.HS
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {ι κ τ θ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype θ]

section
open Connes.Dinur.BridgeLift Real

variable [DecidableEq ι] {A : Op ι}

/-- Spectral square root on the original space. -/
def root (h : 0 ≤ A) := act h (fun i => √(eig h i))

/-- The spectral square root is positive. -/
lemma root_pos (h : 0 ≤ A) : 0 ≤ root h := by
  rw [← map_zero (act h)]
  exact act_mono h (fun i => sqrt_nonneg _)

/-- The spectral square root is self-adjoint. -/
lemma root_star (h : 0 ≤ A) : (root h)ᴴ = root h := act_hermitian h _

/-- Squaring the spectral root recovers the original matrix. -/
lemma root_sq (h : 0 ≤ A) : root h*root h = A := by
  rw [root,← map_mul]
  refine Eq.trans ?_ (act_eig h)
  apply congrArg
  funext i
  exact mul_self_sqrt (eig_nonneg h i)

/-- Reciprocal square root with zero on the kernel. -/
private def inverseRoot (h : 0 ≤ A) := act h (fun i => (√(eig h i))⁻¹)

/-- The inverse square root normalizes to a contraction on the support. -/
private lemma bound (h : 0 ≤ A) : inverseRoot h*A*inverseRoot h ≤ 1 := by
  have e : inverseRoot h*act h (eig h)*inverseRoot h ≤ act h 1 := by
    rw [inverseRoot,← map_mul,← map_mul]
    apply act_mono
    intro i
    change (√(eig h i))⁻¹*eig h i*(√(eig h i))⁻¹ ≤ 1
    rcases (eig_nonneg h i).eq_or_lt with hi|hi
    · rw [← hi]; norm_num
    · have hv := sqrt_pos.mpr hi
      field_simp
      rw [sq_sqrt hi.le]
  rwa [act_eig,map_one] at e

/-- Multiplication by the root after the inverse root preserves the original operator. -/
private lemma cover (h : 0 ≤ A) : A*inverseRoot h*root h = A := by
  have e : act h (eig h)*inverseRoot h*root h = act h (eig h) := by
    rw [inverseRoot,root,← map_mul,← map_mul]
    apply congrArg
    funext i
    change eig h i*(√(eig h i))⁻¹*√(eig h i) = eig h i
    rcases (eig_nonneg h i).eq_or_lt with hi|hi
    · rw [← hi]; norm_num
    · rw [mul_assoc,inv_mul_cancel₀ (sqrt_pos.mpr hi).ne',mul_one]
  rwa [act_eig] at e

/-- Polar factors of Y, allowing a rectangular partial isometry. -/
structure Polar (Y : Matrix κ ι ℂ) where
  X : Op ι
  V : Matrix κ ι ℂ
  pos : 0 ≤ X
  gram : X*X = Yᴴ*Y
  contract : Vᴴ*V ≤ 1
  factor : V*X = Y

/-- A rectangular polar decomposition using a contractive partial factor. -/
def polar (Y : Matrix κ ι ℂ) : Polar Y := by
  have h := gram_nn Y
  refine ⟨root h,Y*inverseRoot h,root_pos h,root_sq h,?_,?_⟩
  · rw [conjTranspose_mul,show (inverseRoot h)ᴴ = inverseRoot h from act_hermitian h _,
      ← Matrix.mul_assoc,Matrix.mul_assoc _ Yᴴ]
    exact bound h
  · have e : Yᴴ*(Y*inverseRoot h*root h-Y) = 0 := by
      rw [Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,cover h,sub_self]
    apply sub_eq_zero.mp
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    rw [conjTranspose_sub,Matrix.sub_mul,e,conjTranspose_mul,conjTranspose_mul,
      Matrix.mul_assoc,Matrix.mul_assoc,e,Matrix.mul_zero,Matrix.mul_zero,sub_self]

namespace Polar
variable {Y : Matrix κ ι ℂ} (p : Polar Y)

/-- The positive polar factor is self-adjoint. -/
lemma star : p.Xᴴ = p.X := p.pos.posSemidef.isHermitian.eq
/-- The positive polar factor has the original Hilbert–Schmidt norm. -/
lemma square : sqF p.X = sqF Y := by rw [sqF,dot,p.star,p.gram]; rfl

/-- The positive polar factor preserves the norm after any right multiplication. -/
theorem remove (Z : Matrix ι τ ℂ) : sqF (p.X*Z) = sqF (Y*Z) := by
  simp only [sqF,dot,conjTranspose_mul,p.star,← Matrix.mul_assoc]
  rw [Matrix.mul_assoc Zᴴ p.X p.X,p.gram,← Matrix.mul_assoc]

end Polar

end

/-! Sandwiched real
trace pairings. A partial polar factor suffices on the full side. -/
section
variable [DecidableEq ι] {X A B : Op ι}

/-- Insert an operator between the two positive square roots. -/
def sandwich (h : 0 ≤ X) (A : Op ι) := root h*A*root h

/-- Evaluate the inner product of two sandwiched matrices by cyclic trace. -/
theorem sand_dot (h : 0 ≤ X) (ha : Aᴴ = A) (B : Op ι) :
    dot (sandwich h A) (sandwich h B) = tr (X*A*X*B) := by
  rw [dot,sandwich,sandwich,conjTranspose_mul,conjTranspose_mul,root_star,ha]
  calc
    _ = tr (root h*(A*X*B)*root h) := by
      simp only [Matrix.mul_assoc,← Matrix.mul_assoc (root h) (root h),root_sq]
    _ = _ := by rw [cycle,root_sq]; simp only [Matrix.mul_assoc]

/-- Trace formula for the squared norm of a self-adjoint sandwich. -/
lemma sand_sq (h : 0 ≤ X) (ha : Aᴴ = A) :
    sqF (sandwich h A) = tr (X*A*X*A) := sand_dot h ha A

/-- Bound the sandwiched energy of a positive contraction by a linear trace. -/
lemma sand_bound (h : 0 ≤ X) (ha : 0 ≤ A) (hu : A ≤ 1) :
    sqF (sandwich h A) ≤ tr (X*A*X) := by
  have hp : 0 ≤ X*A*X := by
    simpa only [h.posSemidef.isHermitian.eq] using
      (ha.posSemidef.conjTranspose_mul_mul_same X).nonneg
  rw [sand_sq h ha.posSemidef.isHermitian.eq]
  exact (bound_right hu hp).trans_eq (by rw [Matrix.mul_one])

omit [DecidableEq ι] in
/-- The real trace of a square is bounded by the squared norm. -/
lemma tr_sq_le (X : Op ι) : tr (X*X) ≤ sqF X := by
  have e := sqF_nn (Xᴴ-X)
  rw [diff,adj,dot,conjTranspose_conjTranspose] at e
  linarith only [e]

omit [DecidableEq ι] in
/-- Twice the sum of two squared norms bounds the squared norm of the sum. -/
lemma plus_le (X Y : Matrix ι κ ℂ) : sqF (X+Y) ≤ 2*sqF X+2*sqF Y := by
  have h := sqF_nn (X-Y)
  rw [diff] at h
  rw [plus]
  linarith only [h]

/-- An orthogonal block of a Hermitian contraction. -/
lemma sand_block (h : 0 ≤ X) {C : Op ι} (hc : Orth C) (hb : Bᴴ = B) :
    sqF (sandwich h (C*B*C)) ≤ sqF (C*B*(C*X*C)) := by
  rw [sand_sq h (by rw [conjTranspose_mul,conjTranspose_mul,hc.star,hb,Matrix.mul_assoc])]
  apply le_trans _ (tr_sq_le _)
  apply le_of_eq
  rw [cycle _ _ (C*B*C)]
  simp only [Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc,hc.sq]
  rw [rotate _ C]
  simp only [← Matrix.mul_assoc,hc.sq]

end

/-! Resolve the squared
Hilbert-Schmidt norm on either side, including after grouping outcomes. -/
section
open Connes.Dinur.BridgeHybrid Connes.Dinur.BridgePath

variable {P A : Type} [Fintype P] [DecidableEq ι] (C : Projectors P ι)

/-- Each effect of a projective measurement is an orthogonal projection. -/
lemma orth (p : P) : Orth (C.E p) := ⟨proj_star C p,C.proj p⟩

omit [DecidableEq ι] in
/-- Trace formula for energy after a left projection. -/
lemma square_left {E : Op ι} (h : Orth E) (X : Matrix ι κ ℂ) :
    sqF (E*X) = tr (Xᴴ*E*X) := by
  rw [sqF,dot,conjTranspose_mul,h.star,← Matrix.mul_assoc,Matrix.mul_assoc Xᴴ E,h.sq]

omit [DecidableEq ι] in
/-- Trace formula for energy after a right projection. -/
lemma square_right {E : Op ι} (h : Orth E) (X : Matrix κ ι ℂ) :
    sqF (X*E) = tr (X*E*Xᴴ) := by
  rw [← adj,conjTranspose_mul,h.star,square_left h,conjTranspose_conjTranspose]

/-- Resolve the Hilbert–Schmidt energy over all left outcomes. -/
theorem resolve_l (X : Matrix ι κ ℂ) :
    ∑ p, sqF (C.E p*X) = sqF X := by
  simp only [square_left (orth C _),← tr_sum,← Matrix.sum_mul,← Matrix.mul_sum,
    C.sum,Matrix.mul_one]
  rfl

/-- Resolve the Hilbert–Schmidt energy over all right outcomes. -/
theorem resolve_r (X : Matrix κ ι ℂ) :
    ∑ p, sqF (X*C.E p) = sqF X := by
  have h := resolve_l C Xᴴ
  rw [adj] at h
  refine Eq.trans ?_ h
  exact sum_congr rfl fun p _ => by rw [← adj (X*C.E p),conjTranspose_mul,proj_star]

variable [Fintype A] [DecidableEq A] (f : P → A) (a : A)

/-- A grouped left outcome accumulates the fine energies in its fiber. -/
lemma group_l (X : Matrix ι κ ℂ) :
    sqF ((BridgeHybrid.group C f).E a*X) =
      ∑ p, if f p = a then sqF (C.E p*X) else 0 := by
  rw [square_left (orth _ _)]
  simp only [BridgeHybrid.group,BridgeHybrid.part,Matrix.mul_sum,Matrix.sum_mul,tr_sum]
  refine sum_congr rfl fun i _ => ?_
  split
  · exact (square_left (orth C i) _).symm
  · simp [tr]

/-- A grouped right outcome accumulates the fine energies in its fiber. -/
lemma group_r (X : Matrix κ ι ℂ) :
    sqF (X*(BridgeHybrid.group C f).E a) =
      ∑ p, if f p = a then sqF (X*C.E p) else 0 := by
  rw [square_right (orth _ _)]
  simp only [BridgeHybrid.group,BridgeHybrid.part,Matrix.mul_sum,Matrix.sum_mul,tr_sum]
  refine sum_congr rfl fun i _ => ?_
  split
  · exact (square_right (orth C i) _).symm
  · simp [tr]

end

/-! Dinur/paper/costcoherent.tex, costenergy.tex eq:varD.
Pinching by a PVM and its action on an individual block. -/
section
open Connes.Dinur.BridgePath

section
variable {P : Type} [Fintype P] [DecidableEq ι] (C : Projectors P ι)

/-- Pinching, linear on all matrices including non-Hermitian inputs. -/
def pinch (X : Op ι) := ∑ p, C.E p*X*C.E p

/-- Off-diagonal part with respect to the measurement blocks. -/
def off (X : Op ι) := X-pinch C X

/-- A left outcome selects its block of the pinched matrix. -/
lemma pinch_left (X : Op ι) (p : P) : C.E p * pinch C X = C.E p * X * C.E p := by
  rw [pinch,Matrix.mul_sum,sum_eq_single p]
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,C.proj]
  · intro q _ h
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,proj_orthogonal C p q (Ne.symm h),
      Matrix.zero_mul,Matrix.zero_mul]
  · simp

/-- A right outcome selects its block of the pinched matrix. -/
lemma pinch_right (X : Op ι) (p : P) : pinch C X * C.E p = C.E p * X * C.E p := by
  rw [pinch,Matrix.sum_mul,sum_eq_single p]
  · rw [Matrix.mul_assoc,C.proj]
  · intro q _ h
    rw [Matrix.mul_assoc,proj_orthogonal C q p h,Matrix.mul_zero]
  · simp

/-- A right outcome of the remainder has left support in its complement. -/
lemma off_right (X : Op ι) (p : P) : off C X * C.E p = (1-C.E p)*X*C.E p := by
  rw [off,Matrix.sub_mul,pinch_right,Matrix.sub_mul,Matrix.one_mul,Matrix.sub_mul]

/-- Each diagonal block of the remainder vanishes. -/
lemma off_block (X : Op ι) (p : P) : C.E p * off C X * C.E p = 0 := by
  rw [Matrix.mul_assoc,off_right,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_sub,
    Matrix.mul_one,C.proj,sub_self,Matrix.zero_mul,Matrix.zero_mul]

/-- Pinching commutes with adjoint. -/
lemma pinch_star (X : Op ι) : (pinch C X)ᴴ = pinch C Xᴴ := by
  simp only [pinch,conjTranspose_sum,conjTranspose_mul,proj_star,Matrix.mul_assoc]

/-- Pinching preserves the identity. -/
lemma pinch_one : pinch C 1 = 1 := by
  simp only [pinch,Matrix.mul_one,C.proj,C.sum]

/-- Pinching is monotone in positive semidefinite order. -/
lemma pinch_mono {A B : Op ι} (h : A ≤ B) : pinch C A ≤ pinch C B := by
  apply sum_le_sum
  intro p _
  simpa only [proj_star] using push_le h (C.E p)

/-- Pinching preserves positivity. -/
lemma pinch_pos {A : Op ι} (h : 0 ≤ A) : 0 ≤ pinch C A := by
  simpa [pinch] using pinch_mono C h

/-- Pinching contracts the Hilbert–Schmidt norm. -/
lemma pinch_sq (X : Op ι) : sqF (pinch C X) ≤ sqF X := by
  rw [← resolve_r C (pinch C X),← resolve_r C X]
  apply sum_le_sum
  intro p _
  rw [pinch_right,Matrix.mul_assoc]
  exact proj_left (orth C p) _

/-- The remainder of a self-adjoint matrix is self-adjoint. -/
lemma off_star {X : Op ι} (h : Xᴴ = X) : (off C X)ᴴ = off C X := by
  rw [off,conjTranspose_sub,pinch_star,h]

/-- Off-diagonal part of an effect is a Hermitian contraction. -/
theorem off_contraction {A : Op ι} (h : 0 ≤ A) (hu : A ≤ 1) :
    (off C A)ᴴ * off C A ≤ 1 := by
  have hl := pinch_pos C h
  have hv := (pinch_mono C hu).trans_eq (pinch_one C)
  have h₁ : 0 ≤ 1-off C A := sub_nonneg.mpr ((sub_le_self _ hl).trans hu)
  have h₂ : 0 ≤ 1+off C A := by
    rw [off,← add_sub_assoc]
    exact sub_nonneg.mpr (hv.trans (le_add_of_nonneg_right h))
  have hm : Commute (1-off C A) (1+off C A) := by
    unfold Commute SemiconjBy
    noncomm_ring
  have e := hm.mul_nonneg h₁ h₂
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,add_comm (off C A) _,
    add_sub_add_right_eq_sub] at e
  rw [off_star C h.posSemidef.isHermitian.eq]
  exact sub_nonneg.mp e

end

/-! The diagonal
comparison is exact up to dropping the opposite readout. -/
variable {P A : Type} [Fintype P] [Fintype A] [DecidableEq A] [DecidableEq ι]
  (C : Projectors P ι) (f : P → A)

/-- Coarsening by a finite visible report. -/
def coarse := BridgeHybrid.group C f

/-- Left multiplication by a coarse effect selects exactly its fine outcomes. -/
lemma coarse_fine (a : A) (p : P) :
    (coarse C f).E a * C.E p = if f p = a then C.E p else 0 :=
  BridgeHybrid.part_mul C f a p

/-- Right multiplication by a coarse effect selects exactly its fine outcomes. -/
lemma fine_coarse (p : P) (a : A) :
    C.E p * (coarse C f).E a = if f p = a then C.E p else 0 := by
  have e := congrArg Matrix.conjTranspose (coarse_fine C f a p)
  rw [conjTranspose_mul,proj_star,proj_star] at e
  rw [e]
  split <;> simp only [proj_star,conjTranspose_zero]

/-- Expand a coarse slice of the pinched matrix over its fiber. -/
lemma coarse_pinch (a : A) (R : Op ι) :
    (coarse C f).E a * pinch C R * (coarse C f).E a =
      ∑ p, if f p = a then C.E p * R * C.E p else 0 := by
  rw [pinch,Matrix.mul_sum,Matrix.sum_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [← Matrix.mul_assoc _ _ (C.E p),← Matrix.mul_assoc,coarse_fine,Matrix.mul_assoc _ (C.E p),
    fine_coarse]
  split <;> simp

omit [DecidableEq ι] in
/-- Evaluate the energy after successive right projections by a trace. -/
lemma project_norm (Y : Matrix κ ι ℂ) {D R : Op ι} (hd : Orth D) (hr : Orth R) :
    sqF (Y*D*R) = tr (Yᴴ*Y*(D*R*D)) := by
  rw [square_right hr,conjTranspose_mul,hd.star]
  rw [← Matrix.mul_assoc (Y*D*R) D,cycle]
  simp only [Matrix.mul_assoc]

variable (Y : Matrix κ ι ℂ) (R : A → Op ι) (hr : ∀ a, Orth (R a))
include hr

/-- Express the diagonal comparison as a sum of fine projected energies. -/
lemma diagonal (a : A) :
    tr (Yᴴ*Y*((coarse C f).E a * pinch C (R a) * (coarse C f).E a)) =
      ∑ p, if f p = a then sqF (Y*C.E p*R (f p)) else 0 := by
  rw [coarse_pinch,Matrix.mul_sum,tr_sum]
  refine sum_congr rfl fun p _ => ?_
  split
  · rename_i e
    rw [project_norm Y (orth C p) (hr _),e]
  · simp [tr]

/-- Remove the opposite readout to upper-bound the diagonal term. -/
theorem diagonal_bound [DecidableEq κ] (B : Projectors A κ) :
    ∑ a, tr ((B.E a*Y)ᴴ*(B.E a*Y)*
      ((coarse C f).E a * pinch C (R a) * (coarse C f).E a)) ≤
    ∑ p, sqF (Y*C.E p*R (f p)) := by
  simp_rw [diagonal C f _ R hr]
  rw [sum_comm]
  refine sum_le_sum fun p _ => ?_
  rw [sum_eq_single (f p)]
  · rw [if_pos rfl,Matrix.mul_assoc (B.E (f p)) Y,Matrix.mul_assoc (B.E (f p))]
    exact proj_left (orth B (f p)) _
  · intro a _ ha
    rw [if_neg (Ne.symm ha)]
  · simp

end

/-! The two sandwiched
factors. The first factor is summed using the actual full PVM. -/
section
variable [DecidableEq ι] [DecidableEq κ] {A P : Type} [Fintype A] [Fintype P]
  {Y : Matrix κ ι ℂ}

namespace Polar
variable (p : Polar Y)

/-- Compress an opposite effect by the contractive polar factor. -/
def compress (B : Op κ) := p.Vᴴ*B*p.V

omit [DecidableEq κ] in
/-- Polar compression preserves positivity. -/
lemma compress_nn {B : Op κ} (hb : 0 ≤ B) : 0 ≤ p.compress B :=
  (hb.posSemidef.conjTranspose_mul_mul_same _).nonneg

/-- Compression of an effect stays below the identity. -/
lemma compress_le {B : Op κ} (hb : B ≤ 1) : p.compress B ≤ 1 :=
  (push_le hb p.V).trans (by rw [Matrix.mul_one]; exact p.contract)

/-- First sandwiched factor for the off-diagonal pairing. -/
def first (B : Op κ) := sandwich p.pos (p.compress B)

/-- Pay one compressed projection's energy by its linear trace. -/
lemma first_sq (B : Projectors A κ) (a : A) :
    sqF (p.first (B.E a)) ≤ tr (p.X*p.compress (B.E a)*p.X) :=
  sand_bound p.pos (p.compress_nn (B.pos a)) (p.compress_le (proj_le (orth B a)))

omit [DecidableEq κ] in
/-- Factor the post-measurement Gram matrix through the compressed projection. -/
lemma gram_full {B : Op κ} (hb : Orth B) :
    (B*Y)ᴴ*(B*Y) = p.X*p.compress B*p.X := by
  rw [conjTranspose_mul,hb.star,← Matrix.mul_assoc,Matrix.mul_assoc Yᴴ B,hb.sq]
  have e := congrArg Matrix.conjTranspose p.factor
  rw [conjTranspose_mul,p.star] at e
  unfold compress
  simp only [Matrix.mul_assoc,p.factor]
  rw [← e]
  simp only [Matrix.mul_assoc]

/-- All first-factor energies together cost at most the original energy. -/
theorem full_cost (B : Projectors A κ) :
    ∑ a, sqF (p.first (B.E a)) ≤ sqF Y := by
  refine (sum_le_sum fun a _ => p.first_sq B a).trans_eq ?_
  rw [← resolve_l B Y]
  exact sum_congr rfl fun a _ => by rw [sqF,dot,p.gram_full (orth B a)]

omit [DecidableEq κ] in
/-- Rewrite the weighted trace as the pairing of two sandwiched factors. -/
lemma pairing {B : Op κ} (hb : Orth B) (Z : Op ι) :
    tr ((B*Y)ᴴ*(B*Y)*Z) = dot (p.first B) (sandwich p.pos Z) := by
  rw [p.gram_full hb,first,sand_dot p.pos (p.compress_nn (proj_pos hb)).posSemidef.isHermitian.eq]

end Polar

variable (C : Projectors P ι) {R D X : Op ι}

/-- Split the second cost into its diagonal leakage and off-diagonal collision terms. D is a
grouped projection. -/
lemma second_cost (h : 0 ≤ X) (hr : Orth R) (hd : Orth D)
    (hc : D*pinch C X*D = pinch C X*D) :
    sqF (sandwich h (D*off C R*D)) ≤
      2*sqF (D*(off C R*pinch C X)*D) + 2*sqF (D*off C X*D) := by
  have he : D*off C R*(D*X*D) =
      D*(off C R*pinch C X)*D + D*off C R*(D*off C X*D) := by
    rw [show off C X = X-pinch C X from rfl,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_sub]
    rw [hc]
    simp only [Matrix.mul_assoc]
    abel
  refine (sand_block h hd (off_star C hr.star)).trans ?_
  rw [he]
  refine (plus_le ..).trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) _)
  rw [Matrix.mul_assoc]
  exact (proj_left hd _).trans (left (off_contraction C (proj_pos hr) (proj_le hr)) _)

end

/-! Resolve ordered
off-diagonal pairs in every coarsened projection. -/
open Connes.Dinur.BridgePath

variable {P A : Type} [DecidableEq P] [Fintype P] [Fintype A] [DecidableEq A] [DecidableEq ι]
  (C : Projectors P ι) (f : P → A)

/-- Block supported on a common coarse outcome. -/
def tile (X : Op ι) (a : A) :=
  (coarse C f).E a * X * (coarse C f).E a

omit [DecidableEq P] in
/-- Every ordered pair is counted once, precisely on a collision. -/
theorem ordered (Y : A → Op ι) :
    ∑ a, sqF (tile C f (Y a) a) =
    ∑ p, ∑ q, if f q = f p then sqF (C.E q * (Y (f p) * C.E p)) else 0 := by
  simp only [tile,coarse,group_r]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_eq_single (f p)]
  · rw [if_pos rfl,Matrix.mul_assoc,group_l]
  · intro b _ hb
    rw [if_neg (Ne.symm hb)]
  · simp

/-- The off-diagonal part preserves unequal blocks and deletes equal blocks. -/
lemma off_entry (Y : Op ι) (p q : P) :
    C.E q * (off C Y * C.E p) = if q = p then 0 else C.E q * (Y*C.E p) := by
  by_cases h : q = p
  · rw [h,← Matrix.mul_assoc,off_block,if_pos rfl]
  · rw [if_neg h,off_right,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_sub,
      Matrix.mul_one,proj_orthogonal C q p h,sub_zero,Matrix.mul_assoc]

omit [DecidableEq ι] in
/-- The zero operator has zero Hilbert–Schmidt energy. -/
lemma zero_sq : sqF (0 : Op ι) = 0 := by simp [sqF,dot,tr]

/-- Sum coarse off-diagonal energies over distinct ordered pairs with the same label. -/
theorem off_ordered (Y : Op ι) :
    ∑ a, sqF (tile C f (off C Y) a) =
    ∑ p, ∑ q, if q ≠ p ∧ f q = f p then sqF (C.E q * (Y*C.E p)) else 0 := by
  rw [ordered C f (fun _ => off C Y)]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  rw [off_entry]
  by_cases h : q = p <;> simp [h,zero_sq]

/-- Resolve the off-diagonal product with a pinched right factor into ordered blocks. -/
theorem off_right_ordered (Y : Op ι) (R : A → Op ι) :
    ∑ a, sqF (tile C f (off C (R a)*pinch C Y) a) =
    ∑ p, ∑ q, if q ≠ p ∧ f q = f p then
      sqF (C.E q * (R (f p)*(C.E p * Y * C.E p))) else 0 := by
  rw [ordered C f (fun a => off C (R a)*pinch C Y)]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  rw [Matrix.mul_assoc (off _ _),pinch_right]
  by_cases h : q = p
  · rw [h,if_pos rfl,if_neg (by simp)]
    simp only [← Matrix.mul_assoc,off_block,Matrix.zero_mul,zero_sq]
  · have he := off_entry C (R (f p)) p q
    rw [if_neg h,← Matrix.mul_assoc,← Matrix.mul_assoc] at he
    simp only [← Matrix.mul_assoc,he,h,ne_eq,not_false_eq_true,true_and]

end MIPStar.GapFormal.HS
