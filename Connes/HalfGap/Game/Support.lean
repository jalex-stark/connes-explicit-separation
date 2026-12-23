import Connes.HalfGap.Base
import Connes.HalfGap.Game.Sharp
import Connes.HalfGap.Lemmas.CutoffPenalty
import Connes.HalfGap.Lemmas.FlagBounds

/-! Generalized inverse, support and the contraction after applying the inverse. -/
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
open Connes.Dinur.BridgeLift
variable {S : Op κ}

/-- Generalized inverse, including zero eigenvalues. -/
def recip (h : 0 ≤ S) := act h (fun i => (BridgeLift.eig h i)⁻¹)

lemma recip_pos (h : 0 ≤ S) : 0 ≤ recip h := by
  rw [← map_zero (act h)]
  exact act_mono h (fun i => inv_nonneg.mpr (eig_nonneg h i))

lemma recip_star (h : 0 ≤ S) : (recip h)ᴴ = recip h := act_hermitian h _

lemma regular (h : 0 ≤ S) : S*recip h*S = S := by
  have e : act h (BridgeLift.eig h)*recip h*act h (BridgeLift.eig h) =
      act h (BridgeLift.eig h) := by
    rw [recip,← map_mul,← map_mul]
    apply congrArg
    funext i
    exact mul_inv_mul_cancel (BridgeLift.eig h i)
  rwa [act_eig] at e

lemma reflexive (h : 0 ≤ S) : recip h*S*recip h = recip h := by
  have e : recip h*act h (BridgeLift.eig h)*recip h = recip h := by
    rw [recip,← map_mul,← map_mul]
    apply congrArg
    funext i
    simpa only [inv_inv] using mul_inv_mul_cancel ((BridgeLift.eig h i)⁻¹)
  rwa [act_eig] at e
variable {t : ℝ} {Y K : Matrix κ ι ℂ}

omit [DecidableEq ι] in
lemma support (h : 0 ≤ S) (ht : 0 < t) (hY : t • (Y*Yᴴ) ≤ S) :
    S*recip h*Y = Y := by
  let N := 1-S*recip h
  have e : N*S = 0 := by
    rw [show N = 1-S*recip h from rfl,Matrix.sub_mul,Matrix.one_mul,regular,sub_self]
  have b := pull_le hY N
  rw [e,Matrix.zero_mul,Matrix.mul_smul,Matrix.smul_mul,← Matrix.mul_assoc,
    Matrix.mul_assoc (N*Y),← conjTranspose_mul] at b
  have g : N*Y*(N*Y)ᴴ ≤ 0 := by
    apply le_of_smul_le_smul_left _ ht
    rw [smul_zero]
    exact b
  have z : N*Y = 0 := by
    have w : (N*Y)ᴴ = 0 := by
      apply Matrix.conjTranspose_mul_self_eq_zero.mp
      rw [conjTranspose_conjTranspose]
      exact le_antisymm g (gram_star_nn _)
    simpa only [conjTranspose_conjTranspose,conjTranspose_zero] using
      congrArg Matrix.conjTranspose w
  rw [show N = 1-S*recip h from rfl,Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at z
  exact z.symm

omit [DecidableEq ι] in
lemma sandwich_cap (h : 0 ≤ S) (hY : t • (Y*Yᴴ) ≤ S) :
    t • ((Yᴴ*recip h*Y)*(Yᴴ*recip h*Y)) ≤ Yᴴ*recip h*Y := by
  have e := push_le hY (recip h)
  rw [recip_star,reflexive,Matrix.mul_smul,Matrix.smul_mul] at e
  have b := push_le e Y
  rw [Matrix.mul_smul,Matrix.smul_mul] at b
  simpa only [Matrix.mul_assoc] using b

lemma cap_one (h : 0 ≤ S) (ht : 0 ≤ t) (hY : t • (Y*Yᴴ) ≤ S) :
    t • (Yᴴ*recip h*Y) ≤ 1 := by
  let B := t • (Yᴴ*recip h*Y)
  have p : 0 ≤ B := smul_nonneg ht ((recip_pos h).posSemidef.conjTranspose_mul_mul_same _).nonneg
  have a : B*B ≤ B := by
    unfold B
    rw [Matrix.smul_mul,Matrix.mul_smul]
    exact smul_le_smul_of_nonneg_left (sandwich_cap h hY) ht
  have b := gram_nn (1-B)
  rw [conjTranspose_sub,conjTranspose_one,p.posSemidef.isHermitian.eq,Matrix.sub_mul,
    Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one] at b
  exact sub_nonneg.mp ((sub_le_self _ (sub_nonneg.mpr a)) |>.trans' b)
end MIPStar.GapFormal.HS.Fine
end

/-! Cross contraction, block cap and the supporting quadratic. -/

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
variable {S : Op κ} {t : ℝ} {Y K : Matrix κ ι ℂ}

lemma cross_contract (h : 0 ≤ S) (ht : 0 ≤ t) (hY : t • (Y*Yᴴ) ≤ S)
    (hK : t • (K*Kᴴ) ≤ S) :
    (t • (Kᴴ*recip h*Y))*(t • (Kᴴ*recip h*Y))ᴴ ≤ 1 := by
  have e := push_le hY (recip h)
  rw [recip_star,reflexive,Matrix.mul_smul,Matrix.smul_mul] at e
  have b := smul_le_smul_of_nonneg_left (push_le e K) ht
  rw [Matrix.mul_smul,Matrix.smul_mul] at b
  refine le_trans ?_ (b.trans (cap_one h ht hK))
  simp only [conjTranspose_smul,star_trivial,conjTranspose_mul,recip_star,
    conjTranspose_conjTranspose,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc,le_refl]

omit [DecidableEq P] in
lemma inverse_cap (h : 0 ≤ S) (ht : 0 < t) (hY : t • (Y*Yᴴ) ≤ S)
    (hb : ∀ i, Y*C.E i*Yᴴ ≤ S) : Cap C (Yᴴ*recip h*Y) t⁻¹ := by
  refine ⟨inv_nonneg.mpr ht.le,((recip_pos h).posSemidef.conjTranspose_mul_mul_same Y).nonneg,
    ?_,?_⟩
  · have b := smul_le_smul_of_nonneg_left (cap_one h ht.le hY) (inv_nonneg.mpr ht.le)
    rwa [inv_smul_smul₀ ht.ne'] at b
  · intro i
    have x : (1:ℝ) • ((Y*C.E i)*(Y*C.E i)ᴴ) ≤ S := by
      rw [one_smul,conjTranspose_mul,proj_star,← Matrix.mul_assoc,
        Matrix.mul_assoc Y,C.proj]
      exact hb i
    have b := push_le (cap_one h (by norm_num) x) (C.E i)
    rw [one_smul,Matrix.mul_one,proj_star,C.proj] at b
    rw [conjTranspose_mul,proj_star,← Matrix.mul_assoc,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,C.proj,Matrix.mul_assoc _ (C.E i),C.proj] at b
    simpa only [Matrix.mul_assoc] using b

lemma inverse_square (h : 0 ≤ S) {U : Op κ} (hu : Uᴴ = U)
    (hs : S*recip h*U = U) : U-S ≤ U*recip h*U-U := by
  have x := congrArg Matrix.conjTranspose hs
  have ss : Sᴴ = S := h.posSemidef.isHermitian.eq
  rw [conjTranspose_mul,conjTranspose_mul,recip_star,hu,ss,← Matrix.mul_assoc] at x
  have b := ((recip_pos h).posSemidef.conjTranspose_mul_mul_same (U-S)).nonneg
  rw [conjTranspose_sub,ss,hu,Matrix.sub_mul,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.mul_sub,x,hs,regular] at b
  exact sub_nonneg.mp b
end MIPStar.GapFormal.HS.Fine
end

/-! The regularized optimum and the error when acting on the matching matrix. -/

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
variable (D : Projectors P κ) (Y : Matrix κ ι ℂ) (t : ℝ)
local notation "G" => matchPart C D Y
local notation "K" => missing C D Y
local notation "U" => G*Yᴴ
local notation "T" => K*Kᴴ

def shift := U + t • (T)

structure Buffer : Prop extends Optimum C D Y where
  small : t ≤ 1/2
  strict : 0 < t

namespace Buffer
variable {C D Y t} (h : Buffer C D Y t)
local notation "S" => shift C D Y t
include h

omit [DecidableEq P] in
lemma psd : 0 ≤ S := add_nonneg h.pos (smul_nonneg h.strict.le (gram_star_nn K))

omit [DecidableEq P] in
lemma dominates (i : P) : Y*C.E i*Yᴴ ≤ S :=
  (h.lower i).trans (le_add_of_nonneg_right (smul_nonneg h.strict.le (gram_star_nn _)))

omit [DecidableEq P] in
lemma residual : t • (T) ≤ S := le_add_of_nonneg_left h.pos

omit [DecidableEq P] in
lemma source : t • (Y*Yᴴ) ≤ S := by
  have a : Y*Gᴴ = U := by
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose] using
      (h.pos.posSemidef.isHermitian.eq)
  have b : Y*Yᴴ ≤ ((2:ℝ) • (U)) + (T) := by
    rw [missing,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,a,two_smul]
    have x := le_add_of_nonneg_right (a:=Y*Yᴴ) (gram_star_nn G)
    convert x using 1
    abel
  refine (smul_le_smul_of_nonneg_left b h.strict.le).trans ?_
  rw [smul_add,smul_smul,shift]
  exact add_le_add_left (by
    simpa only [one_smul] using smul_le_smul_of_nonneg_right
      (show t*2 ≤ 1 from by linarith [h.small]) h.pos) _

def test (h : Buffer C D Y t) := Yᴴ*recip h.psd*Y

lemma bounded : Cap C h.test t⁻¹ := inverse_cap C h.psd h.strict h.source h.dominates

lemma formula : G*h.test-G = K-K*(t • (Kᴴ*recip h.psd*Y)) := by
  have e : G*Yᴴ = S-t • (T) := by rw [shift,add_sub_cancel_right]
  rw [test,← Matrix.mul_assoc,← Matrix.mul_assoc,e,Matrix.sub_mul,Matrix.sub_mul,
    support h.psd h.strict h.source,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.mul_assoc K,Matrix.mul_assoc K]
  change Y-_ - G = (Y-G)-_
  abel

lemma error : sqF (G*h.test-G) ≤ 4*sqF K := by
  rw [h.formula]
  have b := HS.right (cross_contract h.psd h.strict.le h.source h.residual) K
  have e := sqF_nn (K+K*(t • (Kᴴ*recip h.psd*Y)))
  rw [plus] at e
  rw [diff]
  linarith only [e,b]
end Buffer
end MIPStar.GapFormal.HS.Fine
end

/-! The advantage over the fine optimum is bounded by the off-diagonal charge. -/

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
variable (D : Projectors P κ) (Y : Matrix κ ι ℂ) (t : ℝ)
local notation "G" => matchPart C D Y
local notation "K" => missing C D Y
local notation "U" => G*Yᴴ
local notation "T" => K*Kᴴ

namespace Buffer
variable {C D Y t} (h : Buffer C D Y t)
local notation "S" => shift C D Y t
include h

lemma supporting {Q : Op ι} (hq : Orth Q) :
    Y*Q*Yᴴ-S ≤ Y*(Q*off C h.test*Q)*Yᴴ := by
  have e : S*recip h.psd*(Y*Q*Yᴴ) = Y*Q*Yᴴ := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,support h.psd h.strict h.source]
  have a := inverse_square h.psd
    (show (Y*Q*Yᴴ)ᴴ = Y*Q*Yᴴ by
      rw [conjTranspose_mul,conjTranspose_mul,hq.star,conjTranspose_conjTranspose,
        Matrix.mul_assoc]) e
  have b := pull_le (pull_le (sub_le_sub_left h.bounded.diag h.test) Q) Y
  rw [hq.star,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,hq.sq,
    Matrix.mul_sub,Matrix.sub_mul] at b
  refine a.trans ?_
  simpa only [off,test,Matrix.mul_assoc] using b
variable (L : Projectors A κ) (l : P → A)

lemma charge (a : A) :
    sqF (L.E a*Y*(coarse C l).E a)-tr (L.E a*S) ≤ term C L l h.test Y Y a := by
  have b := bound_right (h.supporting (orth (coarse C l) a)) (L.pos a)
  rw [Matrix.mul_sub,tr_sub] at b
  rw [square_right (orth _ a),term_eq]
  apply le_trans _ (le_trans b _)
  · apply le_of_eq
    rw [conjTranspose_mul,proj_star,← Matrix.mul_assoc,cycle]
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc (L.E a) (L.E a),L.proj]
  · apply le_of_eq
    rw [← Matrix.mul_assoc,cycle]
    simp only [tile,conjTranspose_mul,proj_star,Matrix.mul_assoc,
      ← Matrix.mul_assoc (L.E a) (L.E a),L.proj]

lemma total :
    sqF K-wrong L (coarse C l) Y ≤ t*sqF K+∑ a, term C L l h.test Y Y a := by
  have b := sum_le_sum (s:=univ) fun a _ => h.charge L l a
  rw [sum_sub_distrib,← tr_sum,← Matrix.sum_mul,L.sum,Matrix.one_mul,shift,
    tr_add,tr_smul,rotate K,rotate G] at b
  have g : tr (Yᴴ*G) = sqF G := (dot_sym Y G).trans (match_dot C D Y)
  rw [g,show tr (Kᴴ*K) = sqF K from rfl] at b
  have e : sqF K = sqF Y-sqF G := by rw [missing_sq,wrong,match_sq]
  rw [wrong]
  linarith only [b,e]

end Buffer
end MIPStar.GapFormal.HS.Fine
end

/-! Matching terms vanish after removing the left projection. -/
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
variable (D : Projectors P κ) (Y : Matrix κ ι ℂ) (t : ℝ)
local notation "G" => matchPart C D Y
local notation "K" => missing C D Y

omit [DecidableEq P] in
lemma missing_sub (V : Matrix κ ι ℂ) :
    missing C D (Y-V) = missing C D Y - missing C D V := by
  simp only [missing,matchPart,Matrix.mul_sub,Matrix.sub_mul,sum_sub_distrib]
  abel

lemma missing_le : sqF K ≤ sqF Y := by
  rw [missing_sq,wrong]
  exact sub_le_self _ (sum_nonneg fun _ _ => sqF_nn _)

omit [DecidableEq P] in
lemma miss_match : missing C D G = 0 := by
  apply sub_eq_zero.mpr
  change G = ∑ i, D.E i*G*C.E i
  conv_lhs => unfold matchPart
  refine sum_congr rfl fun i _ => ?_
  rw [matchLeft,Matrix.mul_assoc _ (C.E i),C.proj]

lemma match_off (M : Op ι) : G*off C M = missing C D (G*M-G) := by
  rw [missing_sub,miss_match,sub_zero,off,Matrix.mul_sub,missing]
  congr 1
  rw [pinch,Matrix.mul_sum]
  change _ = ∑ i, D.E i*(G*M)*C.E i
  refine sum_congr rfl fun i _ => ?_
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,matchRight,← Matrix.mul_assoc,matchLeft]

omit [DecidableEq P] in
lemma match_zero {V : Matrix κ ι ℂ} (e : ∀ i, D.E i*V*C.E i = 0) :
    dot G V = 0 := by
  rw [matchPart,dot,conjTranspose_sum,Matrix.sum_mul,tr_sum]
  refine sum_eq_zero fun i _ => ?_
  rw [conjTranspose_mul,proj_star,Matrix.mul_assoc,rotate,conjTranspose_mul,proj_star]
  rw [Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc (D.E i),e]
  simp [tr]
variable (M : Op ι) (l : P → A) (a : A)

lemma match_tile :
    G*tile C l (off C M) a = (coarse D l).E a*missing C D (G*M-G)*(coarse C l).E a := by
  rw [← match_off,← Matrix.mul_assoc,matchCoarse,tile]
  simp only [Matrix.mul_assoc]

lemma tile_vanish :
    dot (G*(coarse C l).E a) (G*tile C l (off C M) a) = 0 := by
  have e : G*tile C l (off C M) a*(coarse C l).E a = G*tile C l (off C M) a := by
    rw [tile,Matrix.mul_assoc,Matrix.mul_assoc _ ((coarse C l).E a),(coarse C l).proj]
  rw [dot,conjTranspose_mul,proj_star,Matrix.mul_assoc,rotate,
    Matrix.mul_assoc,e,← dot]
  apply match_zero
  intro i
  rw [match_tile,← Matrix.mul_assoc,← Matrix.mul_assoc,fine_coarse,
    Matrix.mul_assoc _ ((coarse C l).E a),coarse_fine]
  split
  · exact missing_block ..
  · simp

lemma tile_cost {M : Op ι} (hf : Collision μ f δ) (hd : 0 ≤ δ)
    (hb : sqF (G*M-G) ≤ 4*sqF K) :
    μ.E (fun z => ∑ a, sqF (G*tile C (f z) (off C M) a)) ≤ δ*(4*sqF K) := by
  simp only [match_tile]
  exact (crash C D (missing_block C D (G*M-G)) hf hd).trans
    (mul_le_mul_of_nonneg_left ((missing_le C D _).trans hb) hd)
end MIPStar.GapFormal.HS.Fine
end

/-! Bound the two mixed terms and the remaining term quadratic in the matching part. -/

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
variable (D : Projectors P κ) (Y : Matrix κ ι ℂ) (t : ℝ)
local notation "G" => matchPart C D Y
local notation "K" => missing C D Y
variable (L : Z → Projectors A κ) (M : Op ι)
local notation "E" => sqF K

lemma root_times {e : ℝ} (he : 0 ≤ e) (hd : 0 ≤ δ) :
    √e*√(δ*(4*e)) = 2*√δ*e ∧ √(4*e)*√(δ*(4*e)) = 4*√δ*e := by
  rw [sqrt_mul hd,sqrt_mul (show (0:ℝ) ≤ 4 by norm_num),
    show √(4:ℝ) = 2 by norm_num]
  constructor
  · linear_combination (2*√δ)*sq_sqrt he
  · linear_combination (4*√δ)*sq_sqrt he

lemma mixed (hf : Collision μ f δ) (hd : 0 ≤ δ)
    (hb : sqF (G*M-G) ≤ 4*E) :
    μ.E (fun z => ∑ a, term C (L z) (f z) M K G a) ≤ 2*√δ*E := by
  have h := μ.mono fun z => show ∑ a, sqF ((L z).E a*K*(coarse C (f z)).E a) ≤ E by
    rw [← sub_nonneg]
    exact wrong_nn (L z) (coarse C (f z)) K
  rw [Draw.const] at h
  refine le_trans (μ.stack_cs (fun z a => sqF_nn _) (fun z a => sqF_nn _)
    (fun z a => dot_bound _ _)) ?_
  exact (mul_le_mul (sqrt_le_sqrt h) (sqrt_le_sqrt (tile_cost C D Y hf hd hb))
    (sqrt_nonneg _) (sqrt_nonneg _)).trans_eq (root_times (sqF_nn _) hd).1

omit [DecidableEq P] in
lemma missing_cost (Q : Projectors A ι) (B : Projectors A κ) :
    ∑ a, sqF (B.E a*G*Q.E a-G*Q.E a) ≤ 2*wrong B Q Y+2*E := by
  have e : ∑ a, sqF (B.E a*G*Q.E a-G*Q.E a) = sqF (missing Q B G) := by
    rw [← resolve_r Q]
    refine sum_congr rfl fun a _ => ?_
    rw [missing,Matrix.sub_mul,matchRight,diff,diff,dot_sym,add_comm]
  rw [e,show G = Y-K from by rw [missing,sub_sub_cancel],missing_sub]
  have b := sqF_nn (missing Q B Y + missing Q B K)
  rw [plus,missing_sq Q B Y] at b
  rw [diff,missing_sq Q B Y]
  linarith only [b,missing_le Q B K]

lemma clean (hf : Collision μ f δ) (hd : 0 ≤ δ)
    (hb : sqF (G*M-G) ≤ 4*E)
    (he : μ.E (fun z => wrong (L z) (coarse C (f z)) Y) < E) :
    μ.E (fun z => ∑ a, term C (L z) (f z) M G G a) ≤ 4*√δ*E := by
  have e (z : Z) (a : A) : term C (L z) (f z) M G G a =
      dot ((L z).E a*G*(coarse C (f z)).E a-G*(coarse C (f z)).E a)
        (G*tile C (f z) (off C M) a) := by
    rw [dot,conjTranspose_sub,Matrix.sub_mul,tr_sub,← dot,← dot,tile_vanish,sub_zero,term]
  simp only [e]
  have b := μ.mono fun z => missing_cost C D Y (coarse C (f z)) (L z)
  rw [Draw.add,Draw.scale,Draw.const] at b
  have r := le_trans b (show _ ≤ 4*E from by linarith only [he])
  refine le_trans (μ.stack_cs (fun z a => sqF_nn _) (fun z a => sqF_nn _)
    (fun z a => dot_bound _ _)) ?_
  exact (mul_le_mul (sqrt_le_sqrt r) (sqrt_le_sqrt (tile_cost C D Y hf hd hb))
    (sqrt_nonneg _) (sqrt_nonneg _)).trans_eq (root_times (sqF_nn _) hd).2
end MIPStar.GapFormal.HS.Fine
end

/-! Moor guessing inequality, including all four terms of the expansion. -/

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
variable (D : Projectors P κ) (Y : Matrix κ ι ℂ) (t : ℝ)
local notation "G" => matchPart C D Y
local notation "K" => missing C D Y

omit [DecidableEq P] in
lemma term_add (L : Projectors A κ) (l : P → A) (M : Op ι) (a : A)
    (V W : Matrix κ ι ℂ) :
    term C L l M (V+W) (V+W) a = term C L l M V V a + term C L l M V W a +
      term C L l M W V a + term C L l M W W a := by
  simp only [term,dot,Matrix.add_mul,Matrix.mul_add,conjTranspose_add,tr_add]
  ring

def margin (t p : ℝ) : ℝ := 1-t-√(p*((t⁻¹)^2+t⁻¹))-8*√p
variable {C D Y t}

theorem Buffer.guessing (h : Buffer C D Y t) (L : Z → Projectors A κ)
    (hf : Collision μ f δ) (hd : 0 ≤ δ) :
    margin t δ*sqF K ≤ lost C Y L μ f := by
  have he (z : Z) (a : A) :
      term C (L z) (f z) h.test Y Y a = term C (L z) (f z) h.test K K a +
        term C (L z) (f z) h.test K G a + term C (L z) (f z) h.test K G a +
        term C (L z) (f z) h.test G G a := by
    have e := term_add C (L z) (f z) h.test a K G
    rw [show K+G = Y from sub_add_cancel _ _,term_sym C _ _ _ G K h.bounded.star] at e
    exact e
  have w := μ.mono fun z => h.total (L z) (f z)
  simp only [he,sum_add_distrib,Draw.add,Draw.sub,Draw.const,← add_assoc] at w
  have b := mixed C D Y L h.test hf hd h.error
  exact Moor.guessing h.strict.le (sqrt_nonneg _) (sqrt_nonneg _) (sqF_nn _)
    w (h.bounded.polar_cost K hf hd L) b b (clean C D Y L h.test hf hd h.error)

theorem Buffer.controls (h : Buffer C D Y t) (L : Z → Projectors A κ)
    (hf : Collision μ f δ) (hd : 0 ≤ δ) {v : ℝ}
    (hv : 0 ≤ v) (hv' : 1 ≤ v^2*margin t δ) :
    √(sqF K) ≤ v*√(lost C Y L μ f) := by
  have e := Moor.feedback (sqF_nn _) (h.guessing L hf hd) hv'
  simpa only [sqrt_mul (sq_nonneg _),sqrt_sq hv] using sqrt_le_sqrt e

end MIPStar.GapFormal.HS.Fine
end
