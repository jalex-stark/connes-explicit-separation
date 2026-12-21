import Connes.GapFormal.SpectralPrice

/-! Dinur/paper/costweighted.tex, real spectral coordinates for
eq:bothprice. Both real components use exactly the same eigenvalue. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical

namespace Channel
open Wire Hash Leakage

section
variable {F A B ι κ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]

section
open Fee

variable [DecidableEq ι]
variable {T U C V N E : Op ι}

section
open BridgeLift Unitary

namespace Components

variable (h : 0 ≤ T) (x y : ι → ℂ) (k : ι × Bool)

/-- Unitary matrix of eigenvectors of the positive operator. -/
def basis := h.posSemidef.isHermitian.eigenvectorUnitary.val
/-- Read one real or imaginary component in the eigenbasis. -/
def read := if k.2 then (((basis h)ᴴ *ᵥ x) k.1).re else (((basis h)ᴴ *ᵥ x) k.1).im

/-- The eigenvectors span the ambient space. -/
lemma complete : basis h * (basis h)ᴴ = 1 :=
  h.posSemidef.isHermitian.eigenvectorUnitary.property.2

/-- The eigenvectors are orthonormal. -/
lemma orth : (basis h)ᴴ * basis h = 1 :=
  h.posSemidef.isHermitian.eigenvectorUnitary.property.1

/-- Compute the real inner product in these coordinates. -/
lemma inner : ip x y = ∑ q, read h x q * read h y q := by
  have e : ip ((basis h)ᴴ *ᵥ x) ((basis h)ᴴ *ᵥ y) = ip x y := by
    rw [ip_adj,conjTranspose_conjTranspose,mulVec_mulVec,complete,one_mulVec]
  rw [← e,real_pair,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,read,if_true,Bool.false_eq_true,if_false]

/-- Compute the squared norm in these coordinates. -/
lemma square : N₂ x = ∑ q, (read h x q)^2 := by
  simp only [pow_two,← inner,ip_self]

/-- Reading a component preserves subtraction. -/
lemma minus : read h (x-y) k = read h x k-read h y k := by
  simp only [read,mulVec_sub,Pi.sub_apply,Complex.sub_re,Complex.sub_im]
  split <;> rfl

/-- Reading a component preserves addition. -/
lemma plus : read h (x+y) k = read h x k+read h y k := by
  simp only [read,mulVec_add,Pi.add_apply,Complex.add_re,Complex.add_im]
  split <;> rfl

/-- Reading a component preserves real scaling. -/
lemma scalar (r : ℝ) : read h (r • x) k = r*read h x k := by
  simp only [read,Matrix.mulVec_smul,Pi.smul_apply,Complex.real_smul]
  split <;> simp

/-- A spectral multiplier acts by scalar multiplication in each component. -/
lemma apply_diag (f : ι → ℝ) :
    read h (act h f *ᵥ x) k = f k.1*read h x k := by
  have e : (basis h)ᴴ * act h f = diagonal (Complex.ofReal ∘ f)*(basis h)ᴴ := by
    change (basis h)ᴴ * (basis h * _ * (basis h)ᴴ) = _
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,orth,Matrix.one_mul]
  have g : (basis h)ᴴ *ᵥ act h f *ᵥ x =
      diagonal (Complex.ofReal ∘ f) *ᵥ (basis h)ᴴ *ᵥ x := by
    rw [mulVec_mulVec,e,mulVec_mulVec]
  simp only [read,g]
  simp only [mulVec_diagonal,Function.comp_apply]
  split <;> simp

/-- The original operator acts by its eigenvalue in each component. -/
lemma apply_T : read h (T *ᵥ x) k = eig h k.1*read h x k := by
  simpa only [act_eig] using apply_diag h x k (eig h)

end Components
end

/-! Dinur/paper/costweighted.tex eq:bothprice. The tested inequality
applied in the common T basis, without diagonalizing U or C there. -/
open BridgeLift

namespace Joint

variable (j : Joint T U C V N E)
variable (v a b : ι → ℂ)

section
open Components

/-- Terms involving the two auxiliary vectors in the spectral test. -/
def middle (x δ : ι → ℂ) :=
  A₀*N₂ a + 2*b₀*ip a b + d₀*N₂ b - 2*(Fee.r+b₀)*ip a δ - (Fee.r+d₀)*ip b δ +
    K₀*N₂ (T *ᵥ x-Fee.m • a) + ℓ*N₂ (T *ᵥ v-a-b)

/-- Terms involving the input and scaled variance in the spectral test. -/
def leading (z : ι → ℂ) :=
  ip v (j.G *ᵥ v) - 2*ip v ((1-T) *ᵥ j.P *ᵥ z) - ip z (j.P *ᵥ z) +
    rateZ*ip z (j.capOp *ᵥ z)

/-- Compute each coordinate of the weighted shifted operator. -/
lemma on_X (k : ι × Bool) :
    read j.tp (j.X *ᵥ v) k =
    eigenX (eig j.tp k.1) (read j.tp v k) (read j.tp (Z C *ᵥ v) k) := by
  rw [X,W,← mulVec_mulVec,apply_diag,add_mulVec,sub_mulVec,one_mulVec,
    plus,minus,apply_T,eigenX,mulX,Function.comp_apply]
  ring

/-- Sum the scalar inequality over both real components in the common basis. -/
theorem lift :
    0 ≤ j.leading v (Z C *ᵥ v) + middle (T:=T) v a b (j.X *ᵥ v) (v-j.X *ᵥ v) := by
  let z := Z C *ᵥ v
  have h : 0 ≤ ∑ k, Fee.test (eig j.tp k.1) (read j.tp v k) (read j.tp z k)
      (read j.tp a k) (read j.tp b k) :=
    sum_nonneg fun k _ => test_nn _ _ _ _ _ (j.interval k.1)
  refine h.trans_eq ?_
  unfold leading middle
  simp only [Components.inner j.tp,Components.square j.tp,Finset.mul_sum,← sum_add_distrib,
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  simp only [Fee.test,G,P,capOp,sub_mulVec,one_mulVec,minus,apply_T,Components.scalar,
    apply_diag,Function.comp_apply,on_X,z]
  ring

end

/-! Dinur/paper/costweighted.tex. Use U ≥ U² against the entire
two-by-two matrix of coefficients, including the negative cross term (sec:weighted). -/
section
variable (x y : ι → ℂ)

omit [DecidableEq ι] in
/-- Evaluate the positive two by two form using a positive operator. -/
lemma paired {D : Op ι} (h : 0 ≤ D) :
    0 ≤ A₀*ip x (D *ᵥ x) + 2*b₀*ip x (D *ᵥ y) + d₀*ip y (D *ᵥ y) := by
  have e (u : ι → ℂ) : 0 ≤ ip u (D *ᵥ u) :=
    (Complex.nonneg_iff.mp (h.posSemidef.dotProduct_mulVec_nonneg u)).1
  obtain ⟨ha,_,hd⟩ := ab_ok
  have hc : ip y (D *ᵥ x) = ip x (D *ᵥ y) := by
    rw [ip_sym,ip_adj,h.posSemidef.isHermitian.eq]
  have g := e (A₀ • x + b₀ • y)
  simp only [mulVec_add,Matrix.mulVec_smul,ip_add_l,ip_add_r,ip_smul_l,ip_smul_r,hc] at g
  apply nonneg_of_mul_nonneg_right _ ha
  linarith only [g,mul_nonneg (sub_nonneg.mpr hd.le) (e y)]

include j in
/-- Apply the paired estimate to the difference between a contraction and its square. -/
lemma defect :
    0 ≤ A₀*(ip x (U *ᵥ x)-N₂ (U *ᵥ x)) +
      2*b₀*(ip (U *ᵥ x) y-ip (U *ᵥ x) (U *ᵥ y)) +
      d₀*(ip y (U *ᵥ y)-N₂ (U *ᵥ y)) := by
  have e := paired x y (sub_nonneg.mpr (sq_contr j.up j.uu))
  have k := j.up.posSemidef.isHermitian.eq
  simp only [sub_mulVec,ip_sub_r,form_sq k] at e
  rw [ip_adj,ip_adj,k,mulVec_mulVec,← pow_two]
  exact e

include j in
/-- Extract the price of the ordinary failure from the paired inequality. -/
lemma take_main :
    A₀*N₂ (U *ᵥ x) + 2*b₀*ip (U *ᵥ x) (U *ᵥ y) + d₀*N₂ (U *ᵥ y) -
      2*(Fee.r+b₀)*ip (U *ᵥ x) y - (Fee.r+d₀)*ip (U *ᵥ y) y ≤
    (Fee.s*Fee.m)*ip x (U *ᵥ x) - Fee.r*ip (x+y) (U *ᵥ (x+y)) := by
  have h := j.defect x y
  have k := j.up.posSemidef.isHermitian.eq
  have he : ip y (U *ᵥ x) = ip (U *ᵥ x) y := ip_sym ..
  have hf : ip x (U *ᵥ y) = ip (U *ᵥ x) y := by rw [ip_adj,k]
  rw [mulVec_add,ip_add_l,ip_add_r,ip_add_r,he,hf,ip_sym (U *ᵥ y) y]
  unfold A₀ at *
  linarith only [h]

end

/-! Apply the real
two-by-two certificate to the two pieces of Uξ. -/

/-- Express the conjugated reserve as a scalar form and a squared norm. -/
lemma reserve_form :
    ip v ((j.Xᴴ * reserve T U * j.X) *ᵥ v) =
    (Fee.s*Fee.m)*ip (j.X *ᵥ v) (U *ᵥ j.X *ᵥ v) +
      K₀*N₂ (T *ᵥ j.X *ᵥ v - Fee.m • (U *ᵥ j.X *ᵥ v)) := by
  rw [← mulVec_mulVec,← mulVec_mulVec,ip_adj',conjTranspose_conjTranspose,
    reserve,add_mulVec,smul_mulVec,smul_mulVec,ip_add_r,ip_smul_r,ip_smul_r,
    form_sq j.budget_star,sub_mulVec,smul_mulVec]

/-- Pay for the auxiliary vector terms using the reserve and the discrepancy. -/
lemma reserve_plus :
    middle (T:=T) v (U *ᵥ j.X *ᵥ v) (U *ᵥ (v-j.X *ᵥ v)) (j.X *ᵥ v) (v-j.X *ᵥ v) ≤
      ip v ((j.Xᴴ * reserve T U * j.X) *ᵥ v) - Fee.r*ip v (U *ᵥ v) +
      ℓ*N₂ ((T-U) *ᵥ v) := by
  have h := j.take_main (j.X *ᵥ v) (v-j.X *ᵥ v)
  rw [add_sub_cancel] at h
  have e : T *ᵥ v - U *ᵥ j.X *ᵥ v - U *ᵥ (v-j.X *ᵥ v) = (T-U) *ᵥ v := by
    rw [mulVec_sub,sub_mulVec]; abel
  rw [middle,e,j.reserve_form v]
  linarith only [h]

/-- Bound the ordinary failure price by the leading terms and retained squares. -/
lemma main_price :
    Fee.r*ip v (U *ᵥ v) ≤ j.leading v (Z C *ᵥ v) +
      ip v ((j.Xᴴ * reserve T U * j.X) *ᵥ v) + ℓ*N₂ ((T-U) *ᵥ v) := by
  linarith only [j.lift v (U *ᵥ j.X *ᵥ v) (U *ᵥ (v-j.X *ᵥ v)),j.reserve_plus v]

/-! Dinur/paper/costweighted.tex eq:bothC and eq:bothprice. One
part of C pays the primary variance and discrepancy, the rest pays
the scalar inverse along Zξ. -/

include j in
/-- Use mixed variance for the primary credit and squared discrepancy. -/
lemma primary_credit :
    credit*ip v (V *ᵥ v) + ℓ*N₂ ((T-U) *ᵥ v) ≤ g*ip v (C *ᵥ v) := by
  have e := mul_le_mul_of_nonneg_left (to_forms j.lower v) (show 0 ≤ g by norm_num [g])
  have h : (T-U)ᴴ = T-U := by
    rw [conjTranspose_sub,j.tp.posSemidef.isHermitian.eq,j.up.posSemidef.isHermitian.eq]
  rw [add_mulVec,smul_mulVec,smul_mulVec,ip_add_r,ip_smul_r,ip_smul_r,form_sq h] at e
  refine le_trans (le_of_eq ?_) e
  rw [credit,ℓ]; ring

/-- Use the remaining fraction of variance for the inverse edge term. -/
lemma edge_credit :
    rateZ*ip (Z C *ᵥ v) (j.capOp *ᵥ Z C *ᵥ v) ≤ (η-g)*ip v (C *ᵥ v) := by
  have e := to_forms j.pay_cap v
  rw [smul_mulVec,smul_mulVec,ip_smul_r,ip_smul_r,← mulVec_mulVec,← mulVec_mulVec] at e
  rw [ip_adj,j.Z_star]
  exact e

/-- Evaluate the initial operator on a vector. -/
lemma initial_form :
    ip v (j.initial *ᵥ v) =
      ip v (j.G *ᵥ v) + η*ip v (C *ᵥ v) -
      2*ip v ((1-T) *ᵥ j.P *ᵥ Z C *ᵥ v) - ip (Z C *ᵥ v) (j.P *ᵥ Z C *ᵥ v) := by
  have e : ip v (Z C *ᵥ j.P *ᵥ (1-T) *ᵥ v) =
      ip v ((1-T) *ᵥ j.P *ᵥ Z C *ᵥ v) := by
    rw [ip_sym,ip_adj,j.Z_star,ip_adj,j.P_star,ip_adj,j.ys]
  simp only [initial,sub_mulVec,add_mulVec,smul_mulVec,← mulVec_mulVec,
    ip_sub_r,ip_add_r,ip_smul_r] at e ⊢
  rw [e,ip_adj,j.Z_star]
  ring

/-- The initial operator covers the leading terms, primary credit and discrepancy. -/
lemma opposite_price :
    j.leading v (Z C *ᵥ v) + credit*ip v (V *ᵥ v) + ℓ*N₂ ((T-U) *ᵥ v) ≤
    ip v (j.initial *ᵥ v) := by
  rw [j.initial_form,leading]
  linarith only [j.primary_credit v,j.edge_credit v]

end Joint

end

/-! Supply the spectral
comparison hypotheses from one orientation of the actual measurements. -/
section
variable [DecidableEq ι] [Field F] (S : Scan F ι)
open Fee
local notation "Pts" => (Draw.uniform (Point F))

variable (H : Scan F ι) (b : Codes.Bundle F) (Q : Batch F → Projectors Digest ι)
  (k : Masks F) (h : k.Fits b) (p : Oppose S H) (q : ∀ t, S.free (Q t))

/-- Failure of the ordinary point comparison. -/
def ordinary := 1 - valueOp S (primary H)
/-- Combined scalar and batch failure with the corrected batch weight. -/
def mixedLoss := Fee.m • ordinary S H + batchPart S b Q
/-- Mixture of the primary and conditional batch views. -/
def combined := blend (primary H) (BatchView.view k b Q h)

/-- Agreement with the mixture is the complement of mixed failure. -/
lemma mix_value :
    valueOp S (combined H b Q k h) = 1 - mixedLoss S H b Q := by
  rw [combined,value_mix,BatchView.normalized,mixedLoss,batchPart,ordinary,Fee.scale,
    div_eq_mul_inv]
  module

include p in
/-- The ordinary failure is positive. -/
lemma ordinary_pos : 0 ≤ ordinary S H := sub_nonneg.mpr (main_le S H p)

include p in
/-- The ordinary failure is bounded by the identity. -/
lemma ordinary_le : ordinary S H ≤ 1 := sub_le_self _ (main_pos S H p)

include p q in
/-- The mixed failure is at most the total weight. -/
lemma mix_upper : mixedLoss S H b Q ≤ (1+ε) • (1 : Op ι) := by
  rw [← Fee.rate,add_smul]
  exact add_le_add (smul_le_smul_of_nonneg_left (ordinary_le S H p) m_pos.le)
    (smul_le_smul_of_nonneg_left (miss_le S b Q q) sc_pos.le)

include q h in
/-- Retain the scalar term and batch square when bounding leakage. -/
lemma reserve_bound : lossOp S ≤ Fee.s • mixedLoss S H b Q -
    reserve (mixedLoss S H b Q) (ordinary S H) := by
  refine (joint_order S b Q q k h).trans_eq ?_
  rw [reserve,mixedLoss,add_sub_cancel_left,smul_add,smul_smul]
  abel

include p q in
/-- Supply the joint spectral hypotheses from one orientation of the game. -/
theorem joint_play : Joint (mixedLoss S H b Q) (ordinary S H)
    (variance (combined H b Q k h)) (variance (primary H)) (spent S) (D S (spent S)) := by
  have v := main_valid S H p
  have w := BatchView.valid k b Q h S q
  have a : Valid S (combined H b Q k h) := blend_valid S _ _ v w
  have eq := mix_value S H b Q k h
  have hc := bothC S _ _ v w
  change valueOp S (blend (primary H) (BatchView.view k b Q h)) = _ at eq
  rw [eq] at hc
  have e : valueOp S (primary H) - (1 - mixedLoss S H b Q) =
      mixedLoss S H b Q - ordinary S H := by unfold ordinary; abel
  rw [e] at hc
  refine ⟨add_nonneg (smul_nonneg m_pos.le (ordinary_pos S H p)) (batch_pos S b Q q),
    mix_upper S H b Q p q,ordinary_pos S H p,ordinary_le S H p,a.var_pos,hc.1,hc.2,
    spent_pos S,spent_le S,keep_comm S _ a,?_,?_⟩
  · rw [← eq]
    refine (next_step S _ a).trans ?_
    exact add_le_add (add_le_add (smul_le_smul_of_nonneg_left
      (reserve_bound S H b Q k h q) (sub_nonneg.mpr alpha_lt.le)) le_rfl) le_rfl
  · have he := open_first S _ a
    rw [mix_value,sub_sub_cancel] at he
    exact he

end

/-! Dinur/paper/costweighted.tex eq:bothprice and eq:finalbatch.
Combine the two deductions and specialize to the actual primary
and batch measurements. -/
open Fee

variable [DecidableEq ι]
variable {T U C V N E : Op ι}
open BridgeLift

namespace Joint
variable (j : Joint T U C V N E)

include j

/-- Prove the joint operator price retaining the primary variance credit. -/
theorem bothprice (hv : Vᴴ = V) (he : Eᴴ = E) :
    E ≤ (Fee.c+2) • T - Fee.r • U - credit • V := by
  refine form_le he ?_ fun v => ?_
  · simp only [conjTranspose_sub,conjTranspose_smul,star_trivial,hv,
      j.tp.posSemidef.isHermitian.eq,j.up.posSemidef.isHermitian.eq]
  have e := to_forms j.advance v
  rw [add_mulVec,ip_add_r,sub_mulVec,smul_mulVec,ip_sub_r,ip_smul_r] at e
  rw [sub_mulVec,sub_mulVec,smul_mulVec,smul_mulVec,smul_mulVec,
    ip_sub_r,ip_sub_r,ip_smul_r,ip_smul_r,ip_smul_r]
  linarith only [e,j.main_price v,j.opposite_price v]

end Joint

variable [Field F] (S H : Scan F ι) (b : Codes.Bundle F) (Q : Batch F → Projectors Digest ι)

/-- Specialize the operator price to scalar and batch failures in the game. -/
theorem final_batch (k : Masks F) (h : k.Fits b) (p : Oppose S H) (q : ∀ t, S.free (Q t)) :
    D S (spent S) ≤ (2*qP) • ordinary S H + qJ • S.miss b Q -
      credit • variance (primary H) := by
  have j := joint_play S H b Q k h p q
  refine (j.bothprice (main_valid S H p).var_pos.posSemidef.isHermitian.eq
    (D_pos S _ (spent_pos S)).posSemidef.isHermitian.eq).trans_eq ?_
  unfold mixedLoss batchPart qP qJ
  module

end

/-! Dinur/paper/costweighted.tex eq:finalbatch. A local finite
matrix algebra acting as one tensor factor of the players' space. -/
variable {F A B ι κ τ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι]
  [Fintype κ] [Fintype τ]
variable [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]

section

/-- Positive real algebra action of local matrices on the joint system. -/
structure Actor (ι τ : Type) [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ] where
  op : Op ι →ₐ[ℝ] Op τ
  positive : ∀ {X}, 0 ≤ X → 0 ≤ op X

namespace Actor

/-- Act on the left tensor factor. -/
def left (κ : Type) [Fintype κ] [DecidableEq κ] : Actor ι (ι × κ) where
  op := {
    toFun := fun X => X ⊗ₖ (1 : Op κ)
    map_one' := one_kronecker_one
    map_zero' := zero_kronecker _
    map_add' := fun X Y => add_kronecker X Y _
    map_mul' := fun X Y => by rw [← mul_kronecker_mul,Matrix.one_mul]
    commutes' := fun r => by
      rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,
        smul_kronecker,one_kronecker_one] }
  positive h := (h.posSemidef.kronecker PosSemidef.one).nonneg

/-- Act on the right tensor factor. -/
def right (ι : Type) [Fintype ι] [DecidableEq ι] : Actor κ (ι × κ) where
  op := {
    toFun := fun X => (1 : Op ι) ⊗ₖ X
    map_one' := one_kronecker_one
    map_zero' := kronecker_zero _
    map_add' := fun X Y => kronecker_add _ X Y
    map_mul' := fun X Y => by rw [← mul_kronecker_mul,Matrix.one_mul]
    commutes' := fun r => by
      rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,
        kronecker_smul,one_kronecker_one] }
  positive h := (PosSemidef.one.kronecker h.posSemidef).nonneg

variable (l : Actor ι τ) (r : Actor κ τ)
/-- Require the images of two actions to commute. -/
def Opposite := ∀ X Y, Commute (l.op X) (r.op Y)

/-- The two tensor factor actions commute. -/
theorem apart : Opposite (left (ι:=ι) κ) (right (κ:=κ) ι) := by
  intro X Y
  change (X ⊗ₖ (1 : Op κ))*((1 : Op ι) ⊗ₖ Y) = ((1 : Op ι) ⊗ₖ Y)*(X ⊗ₖ (1 : Op κ))
  simp only [← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

/-- Commutation of two actions is symmetric. -/
lemma opp (h : Opposite l r) : Opposite r l := fun X Y => (h Y X).symm

/-- Transport a projective measurement through the action. -/
def pvm (P : Projectors A ι) : Projectors A τ where
  E a := l.op (P.E a)
  pos a := l.positive (P.pos a)
  sum := by rw [← map_sum,P.sum,map_one]
  proj a := by rw [← map_mul,P.proj]

/-- Transport the entire family of line measurements. -/
def reader (S : Scan F ι) : Scan F τ where
  lines := S.lines
  P z w := l.pvm (S.P z w)

/-- The action commutes with finite matrix averages. -/
lemma mix_op (p : Draw A) (X : A → Op ι) :
    mix p.w (fun a => l.op (X a)) = l.op (mix p.w X) := by
  simp only [mix,map_sum,map_smul]

end Actor

end

/-! Pinching, the
local mean and the geometric inverse commute with tensor extension. -/
namespace Actor

variable (l : Actor ι τ) (r : Actor κ τ) (S : Scan F ι) (H : Scan F κ)
  (X : Op ι)

/-- Transporting to opposite factors yields commuting line measurements. -/
lemma opposed (h : Opposite l r) : Oppose (l.reader S) (r.reader H) :=
  fun _ _ _ _ _ _ => (h _ _).symm

/-- A report on the opposite factor commutes with each line outcome. -/
lemma remote (h : Opposite l r) (Q : Projectors Digest κ) :
    (l.reader S).free (r.pvm Q) := fun _ _ _ _ => (h _ _).symm

/-- The action preserves the averaged point measurement. -/
lemma mean_op (z : Point F) (a : F) :
    ((l.reader S).M z).E a = l.op ((S.M z).E a) :=
  l.mix_op (S.lines z) fun w => (S.P z w).E a

/-- The action intertwines pinching by the corresponding projectors. -/
lemma pinch_op (P : Projectors A ι) :
    HS.pinch (l.pvm P) (l.op X) = l.op (HS.pinch P X) := by
  simp only [HS.pinch,pvm,map_sum,map_mul]

variable [Field F]

/-- The action preserves the primary variance. -/
lemma var_op :
    variance (primary (l.reader S)) = l.op (variance (primary S)) := by
  simp only [variance,primary,mean_op,← map_pow,← map_sum,mix_op,map_sub,map_one]

/-- Line pinching commutes with passage to the joint system. -/
lemma D_op :
    D (l.reader S) (l.op X) = l.op (D S X) := by
  unfold D
  change (mix _ (fun z => mix (S.lines z).w fun w => HS.pinch (l.pvm (S.P z w)) _)) = _
  simp only [pinch_op,mix_op]

/-- The mean channel commutes with passage to the joint system. -/
lemma L_op : L (l.reader S) (l.op X) = l.op (L S X) := by
  simp only [L,mean_op,← map_mul,← map_sum,mix_op]

/-- The action preserves the original leakage operator. -/
lemma loss_op :
    lossOp (l.reader S) = l.op (lossOp S) := by
  unfold lossOp
  have e (z w y) : errorOp ((l.reader S).P z w) ((l.reader S).M y) =
      l.op (errorOp (S.P z w) (S.M y)) := by
    simp only [errorOp,mean_op]
    change 1 - ∑ a, (HS.pinch (l.pvm (S.P z w)) (l.op ((S.M y).E a)))^2 = _
    simp only [pinch_op,map_sub,map_one,map_sum,map_pow]
  simp only [e,mix_op]
  rfl

/-- The action intertwines the geometric averages. -/
lemma geo_op :
    geo (l.reader S) (l.op X) = l.op (geo S X) := by
  apply step_inj (l.reader S)
  rw [step_geo,step_eq,L_op,← map_smul l.op Fee.α,← map_sub,← step_eq,step_geo,map_smul]

/-- The action preserves the spent effect. -/
lemma spent_op : spent (l.reader S) = l.op (spent S) := by
  rw [spent,loss_op,← map_one l.op,← map_sub,geo_op,spent,map_sub l.op]

end Actor

end Channel
end MIPStar.GapFormal.ScalePrice
