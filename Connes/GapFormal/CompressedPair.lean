import Connes.GapFormal.AveragePrice
import Connes.GapFormal.GroveEstimate

/-! Dinur/paper/costgrove.tex, opposite mean. A completed square
handles the inverse comparison also when the smaller operand is singular (sec:grove). -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical

namespace Grove
open HS Channel Wire Leakage

variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

section
variable {D Y X : Op ι}

/-- Compress a Hermitian generalized inverse by a dominated positive operator. -/
theorem compress_order (h : 0 ≤ X) (k : X ≤ D) (e : Yᴴ = Y) (g : Y*D*Y = Y) :
    X*Y*X ≤ X := by
  have a := sand_nn h (1-Y*X)
  have b := sand_nn (sub_nonneg.mpr k) (Y*X)
  have p := add_nonneg a b
  rw [conjTranspose_sub,conjTranspose_one,conjTranspose_mul,e,
    h.posSemidef.isHermitian.eq] at p
  apply sub_nonneg.mp
  refine p.trans_eq ?_
  have q : X*Y*D*(Y*X) = X*Y*X := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D,← Matrix.mul_assoc Y,← Matrix.mul_assoc Y D,g]
  calc
    _ = X- X*Y*X - X*Y*X + X*Y*D*(Y*X) := by noncomm_ring
    _ = _ := by rw [q,sub_add_cancel]

variable [Nonempty F] {S : Scan F ι} {f : A → Point F → F}
local notation "Pts" => (Draw.uniform (Point F))
namespace Player
variable (m : Player S f)

open BridgeLift

/-- The spectral reciprocal is an inverse of the dual. -/
lemma inverse_Z : m.invZ*m.Z = 1 := by
  let d : ℝ → ℝ := fun x => 1/x
  have h : fc m.Z_pos d * fc m.Z_pos id = 1 := by
    rw [← map_mul,← map_one (fc m.Z_pos)]
    change act m.Z_pos ((d*id) ∘ eig m.Z_pos) = act m.Z_pos 1
    apply congrArg
    funext i
    change 1/eig m.Z_pos i*eig m.Z_pos i = 1
    exact div_mul_cancel₀ _ (ne_of_gt (lt_of_lt_of_le (by norm_num) (m.eigen_lower i)))
  rw [fc_id] at h
  exact h

/-- Bound the prediction sandwich of the residual by the prediction failure product. -/
theorem compression (a : A) :
    prediction S f a * m.W * prediction S f a ≤ missLabel S f a * prediction S f a := by
  have h := compress_order (prediction_pos S f a)
    (show prediction S f a ≤ m.Z from m.lower (some a))
    (show m.invZᴴ = m.invZ from fc_herm _ _) (by rw [inverse_Z,Matrix.one_mul])
  refine (sandwich_le m.inverse_cap
    (prediction_pos S f a).posSemidef.isHermitian.eq).trans ?_
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,missLabel,Matrix.sub_mul,Matrix.one_mul]
  exact sub_le_sub h le_rfl

end Player

end

/-! Dinur/paper/costgrove.tex, support inverse in the opposite
mean bound. Factor a dominated effect through the positive square root (sec:grove). -/
section
open BridgeLift

variable {X Y W : Op ι}

/-- A dominated positive operator vanishes off the support of the larger operator. -/
lemma supported (w : 0 ≤ W) {c : ℝ} (k : W ≤ c • X)
    (g : X*Y*X = X) : W*Y*X = W := by
  let U := 1 - Y*X
  have e : X*U = 0 := by rw [show U = _ from rfl,Matrix.mul_sub,
    Matrix.mul_one,← Matrix.mul_assoc,g,sub_self]
  have f : root w * U = 0 := by
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    rw [conjTranspose_mul,root_star,← Matrix.mul_assoc,Matrix.mul_assoc Uᴴ,root_sq]
    refine le_antisymm ((push_le k U).trans_eq ?_) (sand_nn w U)
    rw [Matrix.mul_assoc,Matrix.smul_mul,e,smul_zero,Matrix.mul_zero]
  have d : W*U = 0 := by rw [← root_sq w,Matrix.mul_assoc,f,Matrix.mul_zero]
  rw [show U = 1-Y*X from rfl,Matrix.mul_sub,Matrix.mul_one,sub_eq_zero,
    ← Matrix.mul_assoc] at d
  exact d.symm

/-- Construct a Hermitian generalized inverse for a positive operator. -/
lemma generalized (h : 0 ≤ X) :
    ∃ Y : Op ι, Yᴴ = Y ∧ X*Y*X = X ∧ Y*X*Y = Y := by
  let Y := act h (fun i => (eig h i)⁻¹)
  refine ⟨Y,act_hermitian _ _,?_⟩
  have e : act h (eig h) * Y * act h (eig h) = act h (eig h) ∧
      Y * act h (eig h) * Y = Y := by
    unfold Y
    simp only [← map_mul]
    constructor <;> apply congrArg <;> funext i <;>
      simp only [Pi.mul_apply] <;> field_simp
  rwa [act_eig] at e

/-- Factor through the positive square root while controlling the second factor. -/
theorem factor (h : 0 ≤ X) (w : 0 ≤ W) (k : W ≤ (2:ℝ) • X) :
    ∃ V : Op ι, root h * V = W ∧ Vᴴ * V ≤ (2:ℝ) • W := by
  obtain ⟨Y,e,l,r⟩ := generalized h
  have g := congrArg Matrix.conjTranspose (supported w k l)
  simp only [conjTranspose_mul,e,h.posSemidef.isHermitian.eq,w.posSemidef.isHermitian.eq] at g
  refine ⟨root h*Y*W,?_,?_⟩
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,root_sq,Matrix.mul_assoc]
    exact g
  have u := compress_order w k (Y:=(1/2:ℝ) • Y)
    (by rw [conjTranspose_smul,star_trivial,e])
    (by simp only [Matrix.smul_mul,Matrix.mul_smul,r]; module)
  have t := smul_le_smul_of_nonneg_left u (by norm_num : (0:ℝ) ≤ 2)
  rw [Matrix.mul_smul,Matrix.smul_mul,smul_smul,show (2:ℝ)*(1/2)=1 by norm_num,one_smul] at t
  rw [conjTranspose_mul,conjTranspose_mul,e,root_star,w.posSemidef.isHermitian.eq]
  simp only [Matrix.mul_assoc] at t ⊢
  rw [← Matrix.mul_assoc (root h) (root h),root_sq,
    ← Matrix.mul_assoc X Y,← Matrix.mul_assoc Y (X*Y),
    ← Matrix.mul_assoc Y X,r]
  exact t

end

/-! Dinur/paper/costgrove.tex. The two-variable matrix inequality
for the compressed action, by a sum of two positive squares. -/
section

omit [DecidableEq ι] in
/-- Bound the compressed quadratic expression by completing two positive squares (sec:grove). -/
theorem two_squares {X : Op ι} (h : 0 ≤ X) (U V : Op ι) :
    let B := U-X*V
    (3:ℝ) • (Bᴴ*B) - (2:ℝ) • (Bᴴ*X*B) + Uᴴ*V + Vᴴ*U - Vᴴ*V ≤
    (4:ℝ) • (Uᴴ*U) := by
  intro B
  let Y := V-X*V
  have p := gram_nn (U-Y)
  have q := sand_nn h (U+Y)
  refine sub_nonneg.mp ((add_nonneg p (add_nonneg q q)).trans_eq ?_)
  have t (Z : Op ι) : (3:ℝ) • Z = Z+Z+Z := by module
  have s (Z : Op ι) : (4:ℝ) • Z = Z+Z+Z+Z := by module
  simp only [t,s,two_smul,B,Y,conjTranspose_sub,conjTranspose_add,conjTranspose_mul,
    h.posSemidef.isHermitian.eq]
  noncomm_ring

end

/-! Dinur/paper/costgrove.tex, opposite mean. The factor four
charge for the successful-label term in the compressed action. -/
section
variable {X W : Op ι}

/-- Quadratic upper bound in the label failure (sec:grove). -/
def quadratic (X : Op ι) := (3:ℝ) • X - (2:ℝ) • X^2

/-- Charge the compressed quadratic to four times the failure (sec:grove). -/
theorem four (h : 0 ≤ X) (w : 0 ≤ W) (k : W ≤ (2:ℝ) • X) :
    (1-W)*quadratic X*(1-W) ≤ (4:ℝ) • X := by
  obtain ⟨V,he,hv⟩ := factor h w k
  have a := two_squares h (root h) V
  have b : Vᴴ*root h = W := by
    simpa only [conjTranspose_mul,root_star,w.posSemidef.isHermitian.eq] using
      congrArg Matrix.conjTranspose he
  have c : root h-X*V = root h*(1-W) := by
    rw [Matrix.mul_sub,Matrix.mul_one]
    exact congrArg (root h - ·) (by rw [← he,← Matrix.mul_assoc,root_sq])
  dsimp only at a
  rw [c,conjTranspose_mul,conjTranspose_sub,conjTranspose_one,
    w.posSemidef.isHermitian.eq,root_star,he,b,root_sq] at a
  have y : (1-W)*root h*(root h*(1-W)) = (1-W)*X*(1-W) := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc (1-W) (root h),root_sq]
  have z : (1-W)*root h*X*(root h*(1-W)) = (1-W)*X^2*(1-W) := by
    rw [← Matrix.mul_assoc,pow_two]
    conv_lhs => arg 1; arg 1; arg 2; rw [← root_sq h]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (1-W) (root h),root_sq,Matrix.mul_assoc _ (root h) (root h),root_sq]
  rw [y,z,add_assoc _ W W,← two_smul ℝ,add_sub_assoc] at a
  rw [quadratic,Matrix.mul_sub (1-W),Matrix.sub_mul _ _ (1-W),Matrix.mul_smul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.smul_mul]
  exact (le_add_of_nonneg_right (sub_nonneg.mpr hv)).trans a

end

/-! The successful and failure cases
in the estimate for N ℒ(W) N on the opposite side (sec:grove). -/
section
variable [Nonempty F] {S : Scan F ι} {f : A → Point F → F}
local notation "Pts" => (Draw.uniform (Point F))

namespace Player

variable (m : Player S f)

/-- Insert the matching prediction on both sides of the retained effect. -/
lemma insert (a : A) :
    prediction S f a * m.N * prediction S f a ≤ L S m.N := by
  refine (weighted_jensen (Pts) (matchAt S f a)
    (fun z => mean_star S z (f a z)) m.N_pos).trans ?_
  refine m_mono _ fun z => ?_
  exact single_le_sum (f:=fun i => (S.M z).E i * m.N * (S.M z).E i)
    (fun i _ => self_nn m.N_pos (mean_star S z i)) (mem_univ (f a z))

/-- Bound the mean channel applied to the residual by the failure quadratic. -/
lemma action (a : A) : L S m.W ≤ quadratic (missLabel S f a) := by
  rw [W,L_sub]
  refine (sub_le_sub (L_upper S) (m.insert a)).trans ?_
  have e := m.compression a
  unfold W missLabel at e
  rw [Matrix.mul_sub (prediction S f a),Matrix.mul_one,Matrix.sub_mul,
    Matrix.sub_mul,Matrix.one_mul] at e
  rw [quadratic,missLabel,pow_two,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one]
  refine sub_nonneg.mp ?_
  exact (sub_nonneg.mpr e).trans_eq (by module)

/-- Charge the compressed residual action to four times the label failure. -/
theorem paid_success (a : A) :
    m.N*L S m.W*m.N ≤ (4:ℝ) • missLabel S f a := by
  refine (sandwich_le (m.action a) m.N_pos.posSemidef.isHermitian.eq).trans ?_
  have g := four (m.H_pos.trans (m.H_le a)) m.W_pos
    (m.W_failure.trans (m.stop.trans (smul_le_smul_of_nonneg_left (m.H_le a) (by norm_num))))
  rwa [W,sub_sub_cancel] at g

/-- Bound the compressed residual action by total physical success. -/
theorem paid_failure : m.N*L S m.W*m.N ≤ m.good := by
  have g := (L_mono S m.W_le).trans (L_upper S)
  refine (sandwich_le g m.N_pos.posSemidef.isHermitian.eq).trans ?_
  rw [Matrix.mul_one,← pow_two]
  exact m.N_square

end Player
end

/-! Tensor symmetry and the cubic
orientation comparison applied to the two dual operators (sec:grove). -/
open Decoder

variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)

section

omit [DecidableEq ι] [DecidableEq κ] in
/-- Reverse the vector to exchange the order in a tensor pairing. -/
lemma flip_pair (X : Op ι) (Y : Op κ) :
    pair (reverse v) Y X = pair v X Y := by
  unfold pair
  apply congrArg Complex.re
  unfold dotProduct
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun a => ?_
  simp only [Equiv.prodComm_apply,Pi.star_apply,reverse,Matrix.mulVec,dotProduct]
  congr 1
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun b => ?_
  simp only [Equiv.prodComm_apply,kroneckerMap_apply,mul_comm]
  rw [mul_comm (v b.swap)]; rfl

omit [DecidableEq ι] in
/-- Evaluate a positive operator on an arbitrary vector. -/
lemma ip_pos {X : Op ι} (h : 0 ≤ X) (w : ι → ℂ) : 0 ≤ ip w (X *ᵥ w) :=
  (Complex.nonneg_iff.mp (h.posSemidef.dotProduct_mulVec_nonneg w)).1

/-- Control the mixed cubic moment by two neighboring moments. -/
lemma cubic {X : Op ι} {Y : Op κ} (h : 0 ≤ X) (k : 0 ≤ Y) :
    pair v (X^2) Y + pair v (X^2) Y ≤ pair v (X^2*X) 1 + pair v X (Y^2) := by
  let l := (AL).op X
  let r := (BR).op Y
  have he : (l-r)ᴴ = l-r := by
    rw [conjTranspose_sub,((AL).positive h).posSemidef.isHermitian.eq,
      ((BR).positive k).posSemidef.isHermitian.eq]
  have d := ip_pos (self_nn ((AL).positive h) he) v
  have a : (l-r)*l*(l-r) = (AL).op (X^2*X)*(BR).op 1 -
      (AL).op (X^2)*(BR).op Y - (AL).op (X^2)*(BR).op Y +
      (AL).op X*(BR).op (Y^2) := by
    have c : r*l = l*r := (Actor.apart X Y).eq.symm
    rw [map_mul,map_pow,map_pow,map_one,Matrix.mul_one,pow_two,pow_two,
      Matrix.sub_mul,c,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_assoc l r l,c]
    simp only [Matrix.mul_assoc,l,r]
    abel
  rw [a,add_mulVec,sub_mulVec,sub_mulVec,ip_add_r,ip_sub_r,ip_sub_r,
    apart_pair,apart_pair,apart_pair] at d
  linarith only [d]

end

/-! The unsuccessful part of a
successful label is the pairing with the opposite mean mismatch (sec:grove). -/
variable [Nonempty F] {S : Scan F ι} {R : Scan F κ} {f : A → Point F → F}
  (m : Player S f) (n : Player R f)
local notation "Pts" => (Draw.uniform (Point F))

section

/-- Cost of a successful label disagreeing with the opposite point readout. -/
def badPred (R : Scan F κ) := ∑ a, pair v (m.success a) (missLabel R f a)
/-- Mean prediction error over both orientations. -/
def err₂ := (badPred v m R + badPred (reverse v) n S)/2
/-- Mean physical failure over both players. -/
def fail₂ := (pair v m.failure 1 + pair v 1 n.failure)/2
/-- Mean residual over both players. -/
def res₂ := (pair v m.W 1 + pair v 1 n.W)/2

/-- The successful label disagreement cost is nonnegative. -/
lemma bad_pos (R : Scan F κ) : 0 ≤ badPred v m R :=
  sum_nonneg fun a _ => pair_nn v (m.success_pos a) (sub_nonneg.mpr (prediction_cap R f a))

include n in
/-- The opposite dual deficit paired with success is paid by disagreement. -/
lemma cross : pair v m.good n.H ≤ badPred v m R := by
  rw [Player.good,pair_sum_l]
  exact sum_le_sum fun a _ => pair_le_r v (m.success_pos a) (n.H_le a)

/-- Compare the local fallback action to the opposite dual. -/
lemma fallback_cross :
    pair v (m.T₀*m.Z) 1 ≤ pair v m.T₀ n.Z := by
  have q := pair_le_r v m.t0_pos n.fallback
  rw [m.fallback_action,pair_smul_l,← pair_smul_r]
  exact q

/-- Charge both local cubic terms to the two opposite deficits. -/
theorem orientation :
    pair v (m.good*m.H) 1 + pair v 1 (n.good*n.H) ≤
      pair v m.good n.H + pair v m.H n.good := by
  have e := cubic v m.Z_pos n.Z_pos
  have d := cubic (reverse v) n.Z_pos m.Z_pos
  have p := fallback_cross v m n
  have q := fallback_cross (reverse v) n m
  simp only [flip_pair] at d q
  have g : m.good = m.Z^2-(1/4:ℝ) • m.T₀ := eq_sub_of_add_eq m.square.symm
  have h : n.good = n.Z^2-(1/4:ℝ) • n.T₀ := eq_sub_of_add_eq n.square.symm
  simp only [g,h,Player.H,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.smul_mul,
    pair_sub_l,pair_sub_r,pair_smul_l,pair_smul_r]
  linarith only [e,d,p,q]

/-- Bound physical failure by the residual and the prediction error correction. -/
theorem failure_price : fail₂ v m n ≤ res₂ v m n + 106/100*err₂ v m n := by
  have a := pair_le_l v m.excess (zero_le_one (α:=Op κ))
  have b := pair_le_r v (zero_le_one (α:=Op ι)) n.excess
  have c := cross v m n
  have d := cross (reverse v) n m
  rw [flip_pair] at d
  rw [pair_sub_l,pair_smul_l] at a
  rw [pair_sub_r,pair_smul_r] at b
  unfold fail₂ res₂ err₂
  linarith only [a,b,c,d,orientation v m n]

end

/-! The 6L² bound for the change to
a compressed action, with both physical orientations (sec:grove). -/

/-- Sandwich the residual channel output by the retained effect. -/
def Player.compressed {S : Scan F ι} (l : Player S f) := l.N*L S l.W*l.N

/-- Mean cost of the two compressed actions. -/
def compression₂ := (pair v 1 n.compressed + pair v m.compressed 1)/2

/-- Pay for one compressed action using prediction errors in both orientations. -/
theorem charge_opposite :
    pair v 1 n.compressed ≤ 4*badPred v m R + 2*badPred (reverse v) n S := by
  have a : pair v m.good n.compressed ≤ 4*badPred v m R := by
    rw [Player.good,pair_sum_l,badPred,Finset.mul_sum]
    refine sum_le_sum fun g _ => ?_
    rw [← pair_smul_r]
    exact pair_le_r v (m.success_pos g) (n.paid_success g)
  have c := cross (reverse v) n m
  rw [flip_pair] at c
  have b := (pair_le_r v m.failure_pos n.paid_failure).trans (pair_le_l v m.stop n.good_pos)
  rw [Player.failure,pair_sub_l,pair_smul_l] at b
  unfold Player.compressed at *
  linarith only [a,b,c]

/-- The mean compressed cost is at most six times the prediction error. -/
theorem mass_price : compression₂ v m n ≤ 6*err₂ v m n := by
  have a := charge_opposite v m n
  have b := charge_opposite (reverse v) n m
  rw [flip_pair,show reverse (reverse v) = v from rfl] at b
  unfold compression₂ err₂
  linarith only [a,b]

/-- The stopping effect of the completed measurement is physical failure. -/
lemma stopped :
    Enlarge.stop m.measurement Option.isSome = m.failure := by
  simp [Enlarge.stop,Player.measurement]

/-- Game failure for the two completed measurements equals mean physical failure. -/
theorem actual_fail :
    Enlarge.fail m.measurement n.measurement Option.isSome v = fail₂ v m n := by
  rw [Enlarge.fail,stopped,stopped]; rfl

end Grove
end MIPStar.GapFormal.ScalePrice
