import Connes.HalfGap.Base
import Connes.HalfGap.Lemmas.CutoffPenalty
import Connes.HalfGap.Lemmas.FlagBounds

/-! Charge the two orthogonal parts of the polar factor just once. -/
noncomputable section
namespace MIPStar.GapFormal.HS.Fine
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {ι κ τ θ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype θ]
variable [DecidableEq ι] [DecidableEq κ]
variable {Z H P A B : Type} [Fintype Z] [Fintype H] [Fintype P] [DecidableEq P]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {μ : Draw Z} {ν : Draw H} {f : Z → P → A} {g : H → P → B} {δ χ : ℝ}
  (C : Projectors P ι)
variable (X : Op ι)

/-- Full matrices may depend on both indices. Only the correction projection R and the incoming
vector are fixed before exposing the hash (sec:coherent). -/
theorem second_mean (h : 0 ≤ X) (hf : Collision μ f δ) (hg : Collision ν g χ)
    (hd : 0 ≤ δ) (hc : 0 ≤ χ) {R : Z → A → Op ι} (hr : ∀ z a, Orth (R z a))
    (e : Rare μ f R δ) :
    (μ.product ν).E (fun z => ∑ a : A × B, sqF
      (second X C h (jointLabel f g z) (fun a => R z.1 a.1) a)) ≤ 2*(χ*δ)*sqF X := by
  have he := (μ.product ν).mono fun z =>
    second_sum C X h (jointLabel f g z) (fun a => R z.1 a.1) (fun a => hr z.1 a.1)
  rw [Draw.add,Draw.scale,Draw.scale] at he

  have a := hg.diagonal C (pinch C X) hc hd e
  rw [diag_id] at a
  have b := (hf.product hg hc).omitted C (off C X) (mul_nonneg hc hd)
  rw [off_id,off_sq] at b
  linarith only [he,a,b]
variable {Y : Matrix κ ι ℂ}

/-- Bound the coherent remainder by the square root of twice of the joint collision price
(eq:coherent). -/
theorem remainder (p : Polar Y) (hf : Collision μ f δ) (hg : Collision ν g χ)
    (hd : 0 ≤ δ) (hc : 0 ≤ χ) {R : Z → A → Op ι} (hr : ∀ z a, Orth (R z a))
    (e : Rare μ f R δ) (D : Z × H → Projectors (A × B) κ) :
    (μ.product ν).E (fun z => ∑ a : A × B,
      dot (p.first ((D z).E a))
        (second p.X C p.pos (jointLabel f g z) (fun a => R z.1 a.1) a)) ≤
      √(2*(χ*δ))*sqF Y := by
  have h₁ := (μ.product ν).mono fun z => p.full_cost (D z)
  rw [Draw.const] at h₁
  have h₂ := second_mean C p.X p.pos hf hg hd hc hr e
  rw [p.square] at h₂
  refine le_trans ((μ.product ν).stack_cs
    (fun z a => sqF_nn _) (fun z a => sqF_nn _) (fun z a => dot_bound _ _)) ?_
  refine (mul_le_mul (sqrt_le_sqrt h₁) (sqrt_le_sqrt h₂) (sqrt_nonneg _) (sqrt_nonneg _)).trans ?_

  rw [sqrt_mul (by positivity : 0 ≤ 2*(χ*δ))]
  have hh := sq_sqrt (sqF_nn Y)
  exact le_of_eq (by linear_combination √(2*(χ*δ))*hh)

/-- The full PVM can depend on both public indices and on additional fixed inputs. There is no
joint measurability requirement across them (eq:coherent). -/
theorem coherent (Y : Matrix κ ι ℂ) (hf : Collision μ f δ) (hg : Collision ν g χ)
    (hd : 0 ≤ δ) (hc : 0 ≤ χ) {R : Z → A → Op ι} (hr : ∀ z a, Orth (R z a))
    (e : Rare μ f R δ) (D : Z × H → Projectors (A × B) κ) :
    (μ.product ν).E (fun z => ∑ a : A × B,
      sqF ((D z).E a*Y*(coarse C (jointLabel f g z)).E a*R z.1 a.1)) ≤
      μ.E (fun z => ∑ i, sqF (Y*C.E i*R z (f z i)))+√(2*(χ*δ))*sqF Y := by
  have h := (μ.product ν).mono fun z => split_coarse C (polar Y) (jointLabel f g z)
    (fun a => R z.1 a.1) (fun a => hr z.1 a.1) (D z)
  rw [Draw.add] at h
  refine h.trans (add_le_add ?_ (remainder C (polar Y) hf hg hd hc hr e D))
  rw [Draw.product_E]
  simp only [jointLabel,Draw.const,le_refl]
end MIPStar.GapFormal.HS.Fine
end

/-! Operator norm and diagonal energy bounds for the regularized off-diagonal term. -/

noncomputable section

namespace MIPStar.GapFormal.HS.Fine
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgePath Connes.Dinur.BridgeWalsh Matrix Finset Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {ι κ τ θ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype θ]
variable [DecidableEq ι] [DecidableEq κ]
variable {Z H P A B : Type} [Fintype Z] [Fintype H] [Fintype P] [DecidableEq P]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {μ : Draw Z} {ν : Draw H} {f : Z → P → A} {g : H → P → B} {δ χ : ℝ}
  (C : Projectors P ι)
variable {M : Op ι} {u : ℝ}

/-- An operator bounded by u with each diagonal block bounded by identity. -/
structure Cap (C : Projectors P ι) (M : Op ι) (u : ℝ) : Prop where
  nn : 0 ≤ u
  pos : 0 ≤ M
  upper : M ≤ u • (1 : Op ι)
  block : ∀ i, C.E i*M*C.E i ≤ C.E i

omit [DecidableEq ι] in
lemma stretch {u : ℝ} {V : Matrix ι κ ℂ} (h : Vᴴ*V ≤ u • (1:Op κ)) (Y : Matrix κ τ ℂ) :
    sqF (V*Y) ≤ u * sqF Y := by
  have e := HS.mono (push_le h Y)
  rw [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,tr_smul] at e
  simpa only [sqF,dot,conjTranspose_mul,Matrix.mul_assoc] using e

namespace Cap
variable {C} (h : Cap C M u)
include h

omit [DecidableEq P] in
lemma star : Mᴴ = M := h.pos.posSemidef.isHermitian.eq

omit [DecidableEq P] in
lemma diag : pinch C M ≤ 1 := by
  exact (sum_le_sum (s:=univ) fun i _ => h.block i).trans_eq C.sum

omit [DecidableEq P] in
lemma square : M*M ≤ u • M := by
  have hm : Commute M (u • (1:Op ι)-M) := by
    unfold Commute SemiconjBy
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_one,Matrix.one_mul]
  have b := hm.mul_nonneg h.pos (sub_nonneg.mpr h.upper)
  rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one] at b
  exact sub_nonneg.mp b

lemma off_sq_bound : (off C M)ᴴ * off C M ≤ u^2 • (1:Op ι) := by
  let U := u • (1:Op ι)
  have a : 0 ≤ U-off C M := sub_nonneg.mpr
    ((sub_le_self _ (pinch_pos C h.pos)).trans h.upper)
  have b : 0 ≤ U+off C M := by
    have t := pinch_mono C h.upper
    rw [show pinch C (u • (1:Op ι)) = u • pinch C 1 from by
      simp only [pinch,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum],pinch_one] at t
    rw [off,← add_sub_assoc]
    exact sub_nonneg.mpr (t.trans (le_add_of_nonneg_right h.pos))
  have c : Commute (U-off C M) (U+off C M) := by
    unfold Commute SemiconjBy U
    simp only [Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,
      Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul,smul_add,smul_sub]
    abel
  have d := c.mul_nonneg a b
  have w : (U-off C M)*(U+off C M) = u^2 • (1:Op ι) - off C M*off C M := by
    simp only [U,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
      Matrix.one_mul,smul_sub,smul_smul,pow_two]
    abel
  rw [w] at d
  rw [off_star C h.star]
  exact sub_nonneg.mp d

lemma diagonal (i : P) (X : Op ι) :
    sqF (off C M*(C.E i*X)) ≤ u * sqF (C.E i*X) := by
  have b : C.E i*(M*M)*C.E i ≤ u • C.E i := by
    have e := push_le h.square (C.E i)
    rw [proj_star,Matrix.mul_smul,Matrix.smul_mul] at e
    exact e.trans (smul_le_smul_of_nonneg_left (h.block i) h.nn)
  rw [← Matrix.mul_assoc,off_right,Matrix.mul_assoc,Matrix.mul_assoc]
  refine (proj_left (Moving.orth_complement (orth C i)) _).trans ?_
  have e := HS.mono (push_le b X)
  rw [Matrix.mul_smul,Matrix.smul_mul,tr_smul] at e
  rw [square_left (orth C i) X]
  simpa only [sqF,dot,conjTranspose_mul,h.star,proj_star,Matrix.mul_assoc] using e
end Cap
end MIPStar.GapFormal.HS.Fine
end

/-! Moor polar estimate, the two collision charges before Cauchy. -/

noncomputable section

namespace MIPStar.GapFormal.HS.Fine
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgePath Connes.Dinur.BridgeWalsh Matrix Finset Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {ι κ τ θ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype θ]
variable [DecidableEq ι] [DecidableEq κ]
variable {Z H P A B : Type} [Fintype Z] [Fintype H] [Fintype P] [DecidableEq P]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {μ : Draw Z} {ν : Draw H} {f : Z → P → A} {g : H → P → B} {δ χ : ℝ}
  (C : Projectors P ι)

namespace Cap
variable {C} {M X : Op ι} {u : ℝ} (h : Cap C M u)
include h

lemma diagonal_total (X : Op ι) :
    sqF (off C M*pinch C X) ≤ u*sqF (pinch C X) := by
  rw [← resolve_r C,← resolve_r C (pinch C X),Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Matrix.mul_assoc,pinch_right,Matrix.mul_assoc (C.E i)]
  exact h.diagonal _ _

lemma charge (hx : 0 ≤ X) (l : P → A) (a : A) :
    sqF (second X C hx l (fun _ => M) a) ≤
      (√(sqF (tile C l (off C M*pinch C X) a))+
       √(u^2 * sqF (tile C l (off C X) a)))^2 := by
  let D := (coarse C l).E a
  have hd := orth (coarse C l) a
  have hc : D*pinch C X*D = pinch C X*D := coarse_fix C X l a
  have he : D*off C M*(D*X*D) =
      D*(off C M*pinch C X)*D + D*off C M*(D*off C X*D) := by
    rw [show off C X = X-pinch C X from rfl,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_sub]
    rw [hc]
    simp only [Matrix.mul_assoc]
    abel
  refine (sand_block hx hd (off_star C h.star)).trans ?_
  rw [show (coarse C l).E a = D from rfl,he]
  refine (HS.triangle ..).trans (pow_le_pow_left₀ (by positivity)
    (add_le_add le_rfl (sqrt_le_sqrt ?_)) _)
  rw [Matrix.mul_assoc]
  exact (proj_left hd _).trans (stretch h.off_sq_bound _)

lemma price (hx : 0 ≤ X) (hf : Collision μ f δ) (hd : 0 ≤ δ) :
    √(μ.E fun z => ∑ a, sqF (second X C hx (f z) (fun _ => M) a)) ≤
      √δ*(√u*√(sqF (pinch C X))+u*√(sqF (off C X))) := by
  have o := hf.omitted C (off C M*pinch C X) hd
  have b : off C (off C M*pinch C X) = off C M*pinch C X := by
    apply sub_eq_self.mpr
    apply sum_eq_zero
    intro i _
    rw [Matrix.mul_assoc,Matrix.mul_assoc,pinch_right,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,off_block,Matrix.zero_mul,Matrix.zero_mul]
  rw [b] at o
  have a := hf.omitted C (off C X) hd
  rw [off_id] at a
  refine (stack_triangle μ (fun z i => sqF_nn _)
    (fun z i => mul_nonneg (sq_nonneg _) (sqF_nn _))
    (fun z i => h.charge hx (f z) i)).trans ?_
  simp only [← Finset.mul_sum,Draw.scale]
  refine (add_le_add (sqrt_le_sqrt (o.trans (mul_le_mul_of_nonneg_left
    (h.diagonal_total X) hd))) (sqrt_le_sqrt (mul_le_mul_of_nonneg_left a
      (sq_nonneg u)))).trans_eq ?_
  rw [sqrt_mul hd, sqrt_mul h.nn, sqrt_mul (sq_nonneg u),sqrt_sq h.nn,sqrt_mul hd]
  ring
end Cap
end MIPStar.GapFormal.HS.Fine
end

/-! Moor polar estimate for the collision term quadratic in K. -/

noncomputable section

namespace MIPStar.GapFormal.HS.Fine
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgePath Connes.Dinur.BridgeWalsh Matrix Finset Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {ι κ τ θ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype θ]
variable [DecidableEq ι] [DecidableEq κ]
variable {Z H P A B : Type} [Fintype Z] [Fintype H] [Fintype P] [DecidableEq P]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {μ : Draw Z} {ν : Draw H} {f : Z → P → A} {g : H → P → B} {δ χ : ℝ}
  (C : Projectors P ι)
variable (L : Projectors A κ) (l : P → A)
variable (M : Op ι) (Y V : Matrix κ ι ℂ)

def term (a : A) :=
  dot (L.E a*Y*(coarse C l).E a) (V*tile C l (off C M) a)

omit [DecidableEq P] in
lemma term_eq (a : A) : term C L l M Y V a =
    tr ((L.E a*Y)ᴴ*(L.E a*V)*tile C l (off C M) a) := by
  let D := (coarse C l).E a
  have hd : tile C l (off C M) a*D = tile C l (off C M) a := by
    rw [tile,Matrix.mul_assoc,(coarse C l).proj]
  rw [term,dot,conjTranspose_mul,proj_star,Matrix.mul_assoc,rotate,
    Matrix.mul_assoc,Matrix.mul_assoc V,hd]
  simp only [conjTranspose_mul,proj_star,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (L.E a) (L.E a),L.proj]

lemma term_sym (hm : Mᴴ = M) (a : A) :
    term C L l M Y V a = term C L l M V Y a := by
  rw [term_eq,term_eq,← star_tr,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
  have e : (tile C l (off C M) a)ᴴ = tile C l (off C M) a := by
    rw [tile,conjTranspose_mul,conjTranspose_mul,proj_star,off_star C hm,Matrix.mul_assoc]
  rw [e,rotate]
variable {C M} {u : ℝ}

theorem Cap.polar_cost (h : Cap C M u) (hx : Collision μ f δ) (hd : 0 ≤ δ)
    (D : Z → Projectors A κ) :
    μ.E (fun z => ∑ a, term C (D z) (f z) M Y Y a) ≤ √(δ*(u^2+u))*sqF Y := by
  let p := polar Y
  have eq (z : Z) (a : A) : term C (D z) (f z) M Y Y a =
      dot (p.first ((D z).E a)) (second p.X C p.pos (f z) (fun _ => M) a) := by
    rw [term_eq,p.pairing (orth (D z) a)]
    rfl
  simp only [eq]
  have h₁ := μ.mono fun z => p.full_cost (D z)
  rw [Draw.const] at h₁
  have h₂ := h.price p.pos hx hd
  refine le_trans (μ.stack_cs (fun z a => sqF_nn _) (fun z a => sqF_nn _)
    (fun z a => dot_bound _ _)) ?_
  refine (mul_le_mul (sqrt_le_sqrt h₁) h₂ (sqrt_nonneg _) (sqrt_nonneg _)).trans ?_
  have h₃ : (√(sqF (pinch C p.X)))^2+(√(sqF (off C p.X)))^2 = sqF Y := by
    rw [sq_sqrt (sqF_nn _),sq_sqrt (sqF_nn _),off_sq,p.square]
    ring
  have r := Moor.two_blocks (a:=√u) (b:=u) h₃
  rw [sq_sqrt h.nn,add_comm u (u^2)] at r
  have he := sqrt_le_sqrt r
  rw [sqrt_sq (by have := h.nn; positivity),
    sqrt_mul (add_nonneg (sq_nonneg u) h.nn)] at he
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (sqrt_nonneg δ))
    (sqrt_nonneg _)).trans_eq ?_
  rw [sqrt_mul hd]
  linear_combination (√δ*√(u^2+u)) * sq_sqrt (sqF_nn Y)

end MIPStar.GapFormal.HS.Fine
end

/-! Rectangular pinching and the energy on unequal blocks kept by a random grouping. -/
noncomputable section
namespace MIPStar.GapFormal.HS.Fine
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgePath Connes.Dinur.BridgeWalsh Matrix Finset Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {ι κ τ θ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype θ]
variable [DecidableEq ι] [DecidableEq κ]
variable {Z H P A B : Type} [Fintype Z] [Fintype H] [Fintype P] [DecidableEq P]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {μ : Draw Z} {ν : Draw H} {f : Z → P → A} {g : H → P → B} {δ χ : ℝ}
  (C : Projectors P ι)
variable (D : Projectors P κ) (Y : Matrix κ ι ℂ)

/-- Projection of a rectangular matrix onto the matching blocks of two measurements. -/
def matchPart := ∑ i, D.E i*Y*C.E i

def missing := Y-matchPart C D Y

omit [DecidableEq P] in
lemma matchLeft (i : P) : D.E i*matchPart C D Y = D.E i*Y*C.E i := by
  rw [matchPart,Matrix.mul_sum,sum_eq_single i]
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,D.proj]
  · intro j _ h
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,proj_orthogonal D i j (Ne.symm h),
      Matrix.zero_mul,Matrix.zero_mul]
  · simp

omit [DecidableEq P] in
lemma matchRight (i : P) : matchPart C D Y*C.E i = D.E i*Y*C.E i := by
  rw [matchPart,Matrix.sum_mul,sum_eq_single i]
  · rw [Matrix.mul_assoc,C.proj]
  · intro j _ h
    rw [Matrix.mul_assoc,proj_orthogonal C j i h,Matrix.mul_zero]
  · simp

omit [DecidableEq P] in
lemma matchCoarse (l : P → A) (a : A) :
    (coarse D l).E a*matchPart C D Y = matchPart C D Y*(coarse C l).E a := by
  rw [matchPart,Matrix.mul_sum,Matrix.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,coarse_fine,Matrix.mul_assoc _ (C.E i),
    fine_coarse]
  split <;> simp

lemma match_sq : sqF (matchPart C D Y) = ∑ i, sqF (D.E i*Y*C.E i) := by
  rw [← resolve_r C]
  simp only [matchRight]

lemma match_dot : dot (matchPart C D Y) Y = sqF (matchPart C D Y) := by
  rw [match_sq]
  simp only [matchPart,dot,conjTranspose_sum,Matrix.sum_mul,tr_sum]
  apply sum_congr rfl
  intro i _
  rw [square_right (orth C i),cycle,conjTranspose_mul,proj_star]
  simp only [conjTranspose_mul,proj_star,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (D.E i) (D.E i),D.proj,rotate (C.E i)]
  simp only [Matrix.mul_assoc]

lemma missing_sq : sqF (missing C D Y) = wrong D C Y := by
  rw [missing,diff,dot_sym,match_dot,match_sq,wrong]
  ring

lemma missing_block (i : P) : D.E i*missing C D Y*C.E i = 0 := by
  rw [missing,Matrix.mul_sub,matchLeft,Matrix.sub_mul,Matrix.mul_assoc _ (C.E i),
    C.proj,sub_self]

lemma crash {V : Matrix κ ι ℂ} (hv : ∀ i, D.E i*V*C.E i = 0)
    (hf : Collision μ f δ) (hd : 0 ≤ δ) :
    μ.E (fun z => ∑ a, sqF ((coarse D (f z)).E a*V*(coarse C (f z)).E a)) ≤
      δ*sqF V := by
  have eq (l : P → A) : ∑ a, sqF ((coarse D l).E a*V*(coarse C l).E a) =
      ∑ p, ∑ q, if q ≠ p ∧ l q = l p then sqF (D.E q*(V*C.E p)) else 0 := by
    simp only [coarse,group_r]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_eq_single (l p)]
    · rw [if_pos rfl,Matrix.mul_assoc,group_l]
      refine sum_congr rfl fun q _ => ?_
      by_cases h : q = p
      · rw [h,← Matrix.mul_assoc,hv]
        simp [sqF,dot,tr]
      · simp [h]
    · intro b _ hb
      rw [if_neg (Ne.symm hb)]
    · simp
  simp only [eq,μ.sum]
  calc
    _ ≤ ∑ p, ∑ q, δ*sqF (D.E q*(V*C.E p)) :=
      sum_le_sum fun p _ => sum_le_sum fun q _ => hf.pay hd q p (sqF_nn _)
    _ = _ := by simp only [← Finset.mul_sum,resolve_l,resolve_r]
end MIPStar.GapFormal.HS.Fine
end

/-! Attain the dual certificate with a PVM on a common enlarged space. -/

noncomputable section

namespace MIPStar.GapFormal.HS.Fine
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgePath Connes.Dinur.BridgeWalsh Matrix Finset Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {ι κ τ θ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype θ]
variable [DecidableEq ι] [DecidableEq κ]
variable {Z H P A B : Type} [Fintype Z] [Fintype H] [Fintype P] [DecidableEq P]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {μ : Draw Z} {ν : Draw H} {f : Z → P → A} {g : H → P → B} {δ χ : ℝ}
  (C : Projectors P ι)
open ScalePrice ScalePrice.Enlarge
variable (D : Projectors P κ) (Y : Matrix κ ι ℂ)

/-- Dual certificate for fine-outcome guessing. -/
structure Optimum : Prop where
  pos : 0 ≤ matchPart C D Y*Yᴴ
  lower : ∀ i, Y*C.E i*Yᴴ ≤ matchPart C D Y*Yᴴ
variable (l : Dilation P κ κ)

omit [DecidableEq ι] [DecidableEq P] in
lemma lift_sq : sqF (l.W*Y) = sqF Y := by
  rw [sqF,dot,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Yᴴ,l.iso,Matrix.mul_one]
  rfl

omit [DecidableEq P] in
lemma lift_lower {X U : Op κ} (h : X ≤ U) : push l X ≤ push l U :=
  pull_le h l.W

lemma lift_slack (X U : Op κ) (D' : Projectors P (Fin l.n)) (i : P)
    (h : X ≤ U) (he : (l.Wᴴ*D'.E i*l.W)*U = (l.Wᴴ*D'.E i*l.W)*X) :
    D'.E i*push l U = D'.E i*push l X := by
  have b : tr (D'.E i*(push l U - push l X)) = 0 := by
    rw [Matrix.mul_sub,tr_sub,sub_eq_zero,Enlarge.push,Enlarge.push,← Matrix.mul_assoc,
      ← Matrix.mul_assoc (D'.E i) (l.W*X),rotate _ l.Wᴴ,rotate _ l.Wᴴ]
    simpa only [Matrix.mul_assoc] using congrArg tr he
  have z := Optimize.trace_zero (D'.pos i) (sub_nonneg.mpr (lift_lower l h)) b
  have r := congrArg (root (D'.pos i)*·) z
  dsimp only at r
  rw [← Matrix.mul_assoc,root_sq,Matrix.mul_zero,Matrix.mul_sub,sub_eq_zero] at r
  exact r

theorem optimum [Nonempty P] :
    ∃ D' : Projectors P (Fin l.n), Optimum C D' (l.W*Y) := by
  let U := fun i => Y*C.E i*Yᴴ
  have hu (i : P) : 0 ≤ U i := ((C.pos i).posSemidef.mul_mul_conjTranspose_same Y).nonneg
  obtain ⟨m⟩ := Optimize.solve U hu
  obtain ⟨D',hd⟩ := Enlarge.realize l m.T
  have hx (i : P) : push l (U i) = l.W*Y*C.E i*(l.W*Y)ᴴ := by
    simp only [U,Enlarge.push,conjTranspose_mul,Matrix.mul_assoc]
  have hz : matchPart C D' (l.W*Y)*(l.W*Y)ᴴ = push l m.Z := by
    nth_rw 1 [matchPart]
    rw [Matrix.sum_mul,← Matrix.one_mul (push l m.Z),← D'.sum,Matrix.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [lift_slack l _ _ D' i (m.lower i) (by rw [hd i,m.full]),hx]
    simp only [Matrix.mul_assoc]
  refine ⟨D',⟨?_,?_⟩⟩
  · rw [hz]
    exact push_pos l ((hu (Classical.arbitrary P)).trans (m.lower _))
  · intro i
    rw [hz,← hx]
    exact lift_lower l (m.lower i)
open ScalePrice.First.Arc
variable [Nonempty A] (R : Projectors A κ)

omit [DecidableEq P] [DecidableEq A] in
lemma grow_act (a : A) : (grow l R).E a*l.W = l.W*R.E a :=
  by
    unfold grow
    rw [Enlarge.extend_W]
    rfl

omit [Fintype ι] [DecidableEq ι] in
lemma grow_action (a : A) : (grow l R).E a*(l.W*Y) = l.W*(R.E a*Y) := by
  rw [← Matrix.mul_assoc,grow_act,Matrix.mul_assoc]

lemma grow_wrong (Q : Projectors A ι) :
    wrong (grow l R) Q (l.W*Y) = wrong R Q Y := by
  simp only [wrong,lift_sq,grow_action,Matrix.mul_assoc,lift_sq]

end MIPStar.GapFormal.HS.Fine
end
