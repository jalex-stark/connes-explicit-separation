import Connes.Dinur.BridgeWalsh.Cell
import Connes.GapFormal.OrderedBlocks
import Connes.GapFormal.RootBudget

/-! Dinur/paper/costpacked.tex, averaging over a challenge and a
hash index. Different inputs can collide only if both tests agree (sec:packed). -/
noncomputable section
namespace MIPStar.GapFormal.HS

section
open Signal Finset
set_option maxHeartbeats 1100000

variable {Z H P A B : Type} [Fintype Z] [Fintype H] [DecidableEq A] [DecidableEq B]
  {μ : Draw Z} {ν : Draw H} {f : Z → P → A} {g : H → P → B} {δ χ : ℝ}

/-- Only a bound for each ordered pair of distinct inputs is needed. -/
def Collision (μ : Draw Z) (f : Z → P → A) (δ : ℝ) : Prop :=
  ∀ i j, i ≠ j → μ.E (fun z => if f z i = f z j then 1 else 0) ≤ δ

/-- Pair the two reports at independent challenge and hash indices. -/
def jointLabel (f : Z → P → A) (g : H → P → B) (z : Z × H) (p : P) :=
  (f z.1 p,g z.2 p)

variable [DecidableEq P]

/-- Bound the expected contribution of a distinct colliding pair. -/
lemma Collision.pay (e : Collision μ f δ) (hd : 0 ≤ δ) (i j : P) {v : ℝ} (hv : 0 ≤ v) :
    μ.E (fun z => if i ≠ j ∧ f z i = f z j then v else 0) ≤ δ*v := by
  by_cases h : i = j
  · simp only [h,ne_eq,not_true_eq_false,false_and,if_false,Draw.const]
    exact mul_nonneg hd hv
  · have he := mul_le_mul_of_nonneg_right (e i j h) hv
    rw [← μ.scale'] at he
    simpa only [h,ne_eq,not_false_eq_true,true_and,ite_mul,one_mul,zero_mul] using he

omit [DecidableEq P] in
/-- Independent tests of equality multiply the two collision bounds. -/
theorem Collision.product (e : Collision μ f δ) (h : Collision ν g χ)
    (hc : 0 ≤ χ) : Collision (μ.product ν) (jointLabel f g) (χ*δ) := by
  intro i j hij
  have hp (z) : ν.E (fun w =>
      if jointLabel f g (z,w) i = jointLabel f g (z,w) j then 1 else 0) ≤
      χ*(if f z i = f z j then 1 else 0) := by
    by_cases eq : f z i = f z j
    · simpa [jointLabel,eq] using h i j hij
    · simp [jointLabel,eq,Draw.const]
  rw [Draw.product_E]
  refine (μ.mono hp).trans ?_
  rw [μ.scale]
  exact mul_le_mul_of_nonneg_left (e i j hij) hc

omit [Fintype Z] in
/-- With the challenge fixed, drop its equality and keep the independent hash constraint. The
vector may depend arbitrarily on the challenge. -/
lemma Collision.fixed (h : Collision ν g χ) (hc : 0 ≤ χ) (f : Z → P → A) (z : Z)
    (i j : P) {v : ℝ} (hv : 0 ≤ v) :
    ν.E (fun w => if i ≠ j ∧ jointLabel f g (z,w) i = jointLabel f g (z,w) j
      then v else 0) ≤ χ*v := by
  refine le_trans (ν.mono ?_) (h.pay hc i j hv)
  intro w
  simp only [jointLabel,Prod.mk.injEq]
  split
  · rename_i he
    rw [if_pos ⟨he.1,he.2.2⟩]
  · split <;> first | exact le_rfl | exact hv

end

/-! Dinur/paper/costpacked.tex, sec:packed. Use both collision conditions from costcoherent.tex,
eq:coherent. The second factor permits a challenge-dependent projection. -/
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {ι κ τ θ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype θ]

section
variable {Z H P A B : Type} [Fintype Z] [Fintype H] [Fintype P] [DecidableEq P]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [DecidableEq ι]
  {μ : Draw Z} {ν : Draw H} {f : Z → P → A} {g : H → P → B} {δ χ : ℝ}
  (C : Projectors P ι) (X : Op ι)

section

/-- Off-diagonal pairs surviving the visible grouping. -/
theorem Collision.omitted (e : Collision μ f δ) (hd : 0 ≤ δ) :
    μ.E (fun z => ∑ a, sqF (tile C (f z) (off C X) a)) ≤ δ*sqF X := by
  simp only [off_ordered,μ.sum]
  calc
    _ ≤ ∑ p, ∑ q, δ*sqF (C.E q*(X*C.E p)) :=
      sum_le_sum fun p _ => sum_le_sum fun q _ => e.pay hd q p (sqF_nn _)
    _ = _ := by simp only [← Finset.mul_sum,resolve_l,resolve_r]

omit [Fintype Z] in
/-- Challenge-conditional second charge. The projection ignores the hash. -/
lemma Collision.diagonal_fixed (h : Collision ν g χ) (hc : 0 ≤ χ)
    (f : Z → P → A) (z : Z) (R : A → Op ι) :
    ν.E (fun w => ∑ a : A × B, sqF (tile C (jointLabel f g (z,w))
      (off C (R a.1)*pinch C X) a)) ≤ χ*∑ p, sqF (R (f z p)*(C.E p*X*C.E p)) := by
  simp only [off_right_ordered C _ X (fun a : A × B => R a.1),ν.sum]
  calc
    _ ≤ ∑ p, ∑ q, χ*sqF (C.E q*(R (f z p)*(C.E p*X*C.E p))) :=
      sum_le_sum fun p _ => sum_le_sum fun q _ => h.fixed hc f z q p (sqF_nn _)
    _ = _ := by simp only [← Finset.mul_sum,resolve_l]

/-- Apply after fixing the address, seed and previous challenges. -/
def Rare (μ : Draw Z) (f : Z → P → A) (R : Z → A → Op ι) (δ : ℝ) : Prop :=
  ∀ p (Y : Op ι), μ.E (fun z => sqF (R z (f z p)*Y)) ≤ δ*sqF Y

/-- Use the hash collision and the rare challenge projection on the pinched term. -/
theorem Collision.diagonal (h : Collision ν g χ) (hc : 0 ≤ χ) (hd : 0 ≤ δ)
    {R : Z → A → Op ι} (e : Rare μ f R δ) :
    (μ.product ν).E (fun z => ∑ a : A × B, sqF (tile C (jointLabel f g z)
      (off C (R z.1 a.1)*pinch C X) a)) ≤ χ*δ*sqF X := by
  rw [Draw.product_E]
  refine (μ.mono fun z => h.diagonal_fixed C X hc f z (R z)).trans ?_
  rw [μ.scale,μ.sum,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  have ht := mul_le_mul_of_nonneg_left (pinch_sq C X) hd
  rw [← resolve_r C (pinch C X),Finset.mul_sum] at ht
  refine le_trans ?_ ht
  apply sum_le_sum
  intro p _
  rw [pinch_right]
  exact e p _

end

/-! Dinur/paper/costcoherent.tex and costpacked.tex.
Average the second Cauchy factor on the product of the two indices (sec:coherent). -/

omit [DecidableEq P] in
/-- A pinched matrix commutes with its coarse outcome cuts. -/
lemma coarse_fix (l : P → A) (a : A) :
    tile C l (pinch C X) a = pinch C X*(coarse C l).E a := by
  rw [tile,coarse_pinch,pinch,Matrix.sum_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [Matrix.mul_assoc _ (C.E p) ((coarse C l).E a),fine_coarse]
  split <;> simp

/-- Sandwiched off-diagonal part of a test in the given coarse block. -/
def second (X : Op ι) (C : Projectors P ι) (h : 0 ≤ X) (l : P → A) (R : A → Op ι) (a : A) :=
  sandwich h (tile C l (off C (R a)) a)

omit [DecidableEq P] in
/-- Split the second-factor energy into a pinched term and an off-diagonal remainder. -/
theorem second_sum (h : 0 ≤ X) (l : P → A) (R : A → Op ι) (hr : ∀ a, Orth (R a)) :
    ∑ a, sqF (second X C h l R a) ≤
      2*(∑ a, sqF (tile C l (off C (R a)*pinch C X) a))+
      2*(∑ a, sqF (tile C l (off C X) a)) := by
  rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  exact sum_le_sum fun a _ => second_cost C h (hr a) (orth (coarse C l) a)
    (coarse_fix C X l a)

/-- Full matrices may depend on both indices. Only the correction projection R and the incoming
vector are fixed before exposing the hash. -/
theorem second_mean (h : 0 ≤ X) (hf : Collision μ f δ) (hg : Collision ν g χ)
    (hd : 0 ≤ δ) (hc : 0 ≤ χ) {R : Z → A → Op ι} (hr : ∀ z a, Orth (R z a))
    (e : Rare μ f R δ) :
    (μ.product ν).E (fun z => ∑ a : A × B, sqF
      (second X C h (jointLabel f g z) (fun a => R z.1 a.1) a)) ≤ 4*(χ*δ)*sqF X := by
  have he := (μ.product ν).mono fun z =>
    second_sum C X h (jointLabel f g z) (fun a => R z.1 a.1) (fun a => hr z.1 a.1)
  rw [Draw.add,Draw.scale,Draw.scale] at he
  linarith only [he,hg.diagonal C X hc hd e,
    (hf.product hg hc).omitted C X (mul_nonneg hc hd)]

end

/-! Dinur/paper/costcoherent.tex eq:coherent, with the improved
product factor from costpacked.tex. -/
section
open Real

variable {Z H P A B : Type} [Fintype Z] [Fintype H] [Fintype P] [DecidableEq P]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [DecidableEq ι]
  {μ : Draw Z} {ν : Draw H} {f : Z → P → A} {g : H → P → B} {δ χ : ℝ}
  (C : Projectors P ι) (X : Op ι)
variable [DecidableEq κ] {Y : Matrix κ ι ℂ}

omit [DecidableEq ι] [DecidableEq κ] in
/-- Bound the Hilbert–Schmidt pairing by the product of norms. -/
lemma dot_bound (X Y : Matrix κ ι ℂ) : dot X Y ≤ √(sqF X)*√(sqF Y) := by
  rw [← sqrt_mul (sqF_nn _)]
  exact le_sqrt_of_sq_le (cs X Y)

omit [DecidableEq P] in
/-- Separate the fine diagonal contribution from the two-factor error pairing. -/
theorem split_coarse (p : Polar Y) (l : P → A) (R : A → Op ι) (hr : ∀ a, Orth (R a))
    (D : Projectors A κ) :
    ∑ a, sqF (D.E a*Y*(coarse C l).E a*R a) ≤
    (∑ i, sqF (Y*C.E i*R (l i)))+
    ∑ a, dot (p.first (D.E a)) (second p.X C p.pos l R a) := by
  refine le_trans ?_ (add_le_add_left (diagonal_bound C l Y R hr D) _)
  rw [← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [project_norm _ (orth _ _) (hr a),second,← p.pairing (orth D a)]
  simp only [tile,off,Matrix.mul_sub,Matrix.sub_mul,tr_sub]
  exact le_of_eq (by ring)

/-- Bound the coherent remainder by twice the square root of the joint collision price. -/
theorem coherent_remainder (p : Polar Y) (hf : Collision μ f δ) (hg : Collision ν g χ)
    (hd : 0 ≤ δ) (hc : 0 ≤ χ) {R : Z → A → Op ι} (hr : ∀ z a, Orth (R z a))
    (e : Rare μ f R δ) (D : Z × H → Projectors (A × B) κ) :
    (μ.product ν).E (fun z => ∑ a : A × B,
      dot (p.first ((D z).E a))
        (second p.X C p.pos (jointLabel f g z) (fun a => R z.1 a.1) a)) ≤
      2*√(χ*δ)*sqF Y := by
  have h₁ := (μ.product ν).mono fun z => p.full_cost (D z)
  rw [Draw.const] at h₁
  have h₂ := second_mean C p.X p.pos hf hg hd hc hr e
  rw [p.square] at h₂
  refine le_trans ((μ.product ν).stack_cs
    (fun z a => sqF_nn _) (fun z a => sqF_nn _) (fun z a => dot_bound _ _)) ?_
  refine (mul_le_mul (sqrt_le_sqrt h₁) (sqrt_le_sqrt h₂) (sqrt_nonneg _) (sqrt_nonneg _)).trans ?_
  rw [sqrt_mul (by positivity : 0 ≤ 4*(χ*δ)),sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
    show √4 = 2 by norm_num]
  have hh := sq_sqrt (sqF_nn Y)
  exact le_of_eq (by linear_combination 2*√(χ*δ)*hh)

/-- The full PVM can depend on both public indices and on additional fixed inputs. There is no
joint measurability requirement across them. -/
theorem coherent (Y : Matrix κ ι ℂ) (hf : Collision μ f δ) (hg : Collision ν g χ)
    (hd : 0 ≤ δ) (hc : 0 ≤ χ) {R : Z → A → Op ι} (hr : ∀ z a, Orth (R z a))
    (e : Rare μ f R δ) (D : Z × H → Projectors (A × B) κ) :
    (μ.product ν).E (fun z => ∑ a : A × B,
      sqF ((D z).E a*Y*(coarse C (jointLabel f g z)).E a*R z.1 a.1)) ≤
      μ.E (fun z => ∑ i, sqF (Y*C.E i*R z (f z i)))+2*√(χ*δ)*sqF Y := by
  have h := (μ.product ν).mono fun z => split_coarse C (polar Y) (jointLabel f g z)
    (fun a => R z.1 a.1) (fun a => hr z.1 a.1) (D z)
  rw [Draw.add] at h
  refine h.trans (add_le_add ?_ (coherent_remainder C (polar Y) hf hg hd hc hr e D))
  rw [Draw.product_E]
  simp only [jointLabel,Draw.const,le_refl]

end

/-! Dinur/paper/costcoherent.tex eq:off. Account for the omitted
blocks using the Hilbert-Schmidt orthogonal projection onto a
measurement's diagonal. -/
section
open Connes.Dinur.BridgePath

variable {P A : Type} [Fintype P] [Fintype A] [DecidableEq A] [DecidableEq ι]
  (C : Projectors P ι) (f : P → A)

/-- Resolve pinched energy into its diagonal blocks. -/
lemma diag_sum (X : Op ι) :
    sqF (pinch C X) = ∑ i, sqF (C.E i*X*C.E i) := by
  rw [← resolve_r C (pinch C X)]
  simp only [pinch_right]

/-- Pinching twice has the same effect as pinching once. -/
lemma diag_id (X : Op ι) : pinch C (pinch C X) = pinch C X := by
  apply BridgeWalsh.proj_ext C
  intro i
  rw [pinch_right,pinch_left,Matrix.mul_assoc _ _ (C.E i),C.proj,pinch_right]

/-- Removing diagonal blocks twice leaves the same remainder. -/
lemma off_id (X : Op ι) : off C (off C X) = off C X := by
  have e : pinch C (off C X) = 0 := by simp only [pinch,off_block,sum_const_zero]
  rw [show off C (off C X) = off C X - pinch C (off C X) from rfl,e,sub_zero]

/-- Pairing with the pinched matrix gives its squared norm. -/
lemma diag_dot (X : Op ι) : dot X (pinch C X) = sqF (pinch C X) := by
  rw [diag_sum,dot,pinch,Matrix.mul_sum,tr_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [square_right (orth C i),conjTranspose_mul,proj_star,
    rotate _ (Xᴴ*C.E i)]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc Xᴴ (C.E i) (C.E i),C.proj]

/-- Pinching and deleting the diagonal give a Pythagorean decomposition. -/
theorem off_sq (X : Op ι) : sqF (off C X) = sqF X - sqF (pinch C X) := by
  rw [off,diff,diag_dot]
  ring

/-- A finer pinching already fixes every coarser block. -/
lemma nested (X : Op ι) : pinch (coarse C f) (pinch C X) = pinch C X := by
  apply BridgeWalsh.proj_ext (coarse C f)
  intro a
  rw [pinch_right]
  exact coarse_fix C X f a

/-- Lost mass for the fine and the coarse measurement. -/
theorem nested_loss (X : Op ι) :
    sqF (off (coarse C f) X) + (∑ a, sqF (tile C f (off C X) a)) = sqF (off C X) := by
  have he : off (coarse C f) (off C X) = off (coarse C f) X := by
    have h : pinch (coarse C f) (off C X) = pinch (coarse C f) X - pinch C X := by
      conv_rhs => rhs; rw [← nested C f X]
      simp only [off,pinch,Matrix.mul_sub,Matrix.sub_mul,sum_sub_distrib]
    rw [off,h,off,off]
    abel
  rw [← he,off_sq,diag_sum]
  unfold tile
  ring

end

/-! For a rectangular input,
Cauchy on the two sandwiched projections gives the commutator bound
after summing over the readout. No singular-basis extension is needed. -/
variable {A P : Type} [Fintype A] [Fintype P] [DecidableEq ι] [DecidableEq κ]
  (D : Projectors A κ) (C : Projectors A ι) (Y : Matrix κ ι ℂ)

/-- Mass on unequal compared summaries. -/
def wrong := sqF Y - ∑ a, sqF (D.E a*Y*C.E a)

/-- The mismatched outcome mass is nonnegative. -/
lemma wrong_nn : 0 ≤ wrong D C Y := by
  apply sub_nonneg.mpr
  refine (sum_le_sum fun a _ => proj_right (orth C a) (D.E a*Y)).trans_eq ?_
  exact resolve_l D Y

namespace Polar
variable {Y} (p : Polar Y)

omit [DecidableEq κ] in
/-- Exchange the two factors in the sandwiched projection's squared norm. -/
lemma second_sq {L : Op ι} (hl : Orth L) :
    sqF (sandwich p.pos L) = sqF (L*p.X*L) := by
  rw [sand_sq p.pos hl.star,square_right hl,conjTranspose_mul,hl.star,p.star]
  rw [rotate _ (p.X*L)]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc p.X L L,hl.sq]

/-- Represent the matching energy by a sandwiched pairing. -/
theorem cross_match (a : A) :
    sqF (D.E a*Y*C.E a) =
      dot (p.first (D.E a)) (sandwich p.pos (C.E a)) := by
  rw [← p.pairing (orth D a),square_right (orth C a),cycle]

/-- The omitted mass is at most twice the physical mismatch mass. -/
theorem coarse_control : sqF (off C p.X) ≤ 2*wrong D C Y := by
  have h (a : A) : 2*sqF (D.E a*Y*C.E a) ≤
      sqF (p.first (D.E a))+sqF (C.E a*p.X*C.E a) := by
    have e := sqF_nn (p.first (D.E a) - sandwich p.pos (C.E a))
    rw [diff,p.second_sq (orth C a),← p.cross_match D C] at e
    exact sub_nonneg.mp e
  have he := sum_le_sum (s:=univ) fun a _ => h a
  rw [sum_add_distrib,← Finset.mul_sum,← diag_sum] at he
  rw [off_sq,p.square,wrong]
  linarith only [he,p.full_cost D]

end Polar

variable {Z : Type} [Fintype Z] [DecidableEq P] [DecidableEq A]
  {μ : Draw Z} {f : Z → P → A} {χ : ℝ}

/-- Grouping varies with the public seed. Use any upper bound on the collision probability, so
the joint label can include extra fields. -/
theorem Collision.controls (C : Projectors P ι) (D : Z → Projectors A κ)
    (e : Collision μ f χ) (hc : 0 ≤ χ) :
    (1-χ)*sqF (off C (polar Y).X) ≤
      2*μ.E (fun z => wrong (D z) (coarse C (f z)) Y) := by
  let X := (polar Y).X
  have h := μ.mono fun z => (polar Y).coarse_control (D z) (coarse C (f z))
  rw [μ.scale] at h
  have h₁ := e.omitted C (off C X) hc
  rw [off_id] at h₁
  have h₂ := μ.cong fun z => nested_loss C (f z) X
  rw [μ.add,μ.const] at h₂
  unfold X at *
  linarith only [h,h₁,h₂]

end MIPStar.GapFormal.HS
