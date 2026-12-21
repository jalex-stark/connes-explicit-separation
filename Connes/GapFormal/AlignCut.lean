import Connes.GapFormal.ForwardChange
import Connes.GapFormal.ResolvedRoot

/-! Dinur/paper/costcoherent.tex eq:shortprefix. The four changes
used by either physical placement of a prefix. All are paid by the
one active measured cost at the same pair. -/
noncomputable section

namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

namespace Forward
variable {ι J : Type} [Fintype ι] [DecidableEq ι] {R E : Op ι}
  {z u v : ι → ℂ} {k T U V : ℝ} {price : J → Penalty}

omit [DecidableEq ι] in
/-- Transfer rejection to one local vector using its loss and displacement charge. -/
lemma one_change (hr : Orth R) (he : Orth E) (hc : R*E = E*R) (hz : R *ᵥ z = z)
    (ht : Support k T) (hp : Funds price 1 (1/(k*T-1)) T)
    (cu : Cost price (N₂ (z-u)) (N₂ (R *ᵥ (z-u))) U) :
    N₂ (E *ᵥ u) ≤ T*(k*N₂ (E *ᵥ z)+U) := by
  have e := projected_event hr he hc hz (t:=1/(k*T-1)+1)
    (by linarith only [ht.positive]) u
  rw [Moving.weight,add_sub_cancel_right,Support.inverse] at e
  linarith only [e,hp.use cu (sq_nonnegative _)]

end Forward

namespace Stack
variable {X Y A B ι κ L : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty X] [Nonempty Y] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Fintype L] [DecidableEq L] {G : Game X Y A B} {t : Tariff} (b : Fees t)
  (S : Exposure G b.price ι κ) (x : X) (y : Y) (f : A → L) (g : B → L)

/-- Both directions of the full/prefix transfer and both disagreement costs on the corresponding
one-prompt vectors. -/
theorem prefix_change (sep : Signal.Separate S)
    (h : ∀ u v, G.V x y u v = true → f u = g v) :
    let E := miss (readL (S.P x) f) (readR (S.Q y) g)
    let R := S.both x y
    let z := b.TK*(t.k*Signal.loss S x y+S.D x y)
    N₂ (S.v y-(1-E) *ᵥ (R *ᵥ S.u x)) ≤ z ∧
    N₂ (S.u x-(1-E) *ᵥ (R *ᵥ S.v y)) ≤ z ∧
    N₂ (E *ᵥ S.u x) ≤ z ∧ N₂ (E *ᵥ S.v y) ≤ z := by
  obtain ⟨U,V,hd,cu,cv⟩ := sep x y
  have hu := (sq_nonnegative _).trans cu.full
  have hv := (sq_nonnegative _).trans cv.full
  let j := fun a c => decide (f a ≠ g c)
  let E := losing (S.P x) (S.Q y) j
  have hi : N₂ (E *ᵥ S.z x y) ≤ Signal.loss S x y :=
    restrict_event (good:=G.V x y) (S.P x) (S.Q y) j (fun a c e => by simp [j,h a c e]) _
  have he := losing_orth (S.P x) (S.Q y) j
  have hc := losing_comm (S.P x) (S.Q y) j
  have ht := (b.short.funds.pos.trans b.short.funds.cost).le
  have hp := S.orth x y
  have hz := S.fix_z x y
  dsimp only
  rw [read_miss,hd]
  change N₂ (S.v y-(1-E) *ᵥ (S.both x y *ᵥ S.u x)) ≤ _ ∧
    N₂ (S.u x-(1-E) *ᵥ (S.both x y *ᵥ S.v y)) ≤ _ ∧
    N₂ (E *ᵥ S.u x) ≤ _ ∧ N₂ (E *ᵥ S.v y) ≤ _
  refine ⟨?_,?_,?_,?_⟩
  · exact (Forward.transfer hp he hc hz b.short b.fee.2.2 b.prefix_cost b.half cu cv).trans
      (mul_le_mul_of_nonneg_left (add_le_add_left
        (mul_le_mul_of_nonneg_left hi t.pos.1.le) _) ht)
  · refine (Forward.transfer hp he hc hz b.short b.fee.2.2 b.prefix_cost b.half cv cu).trans ?_
    rw [add_comm V U]
    exact mul_le_mul_of_nonneg_left (add_le_add_left
      (mul_le_mul_of_nonneg_left hi t.pos.1.le) _) ht
  · exact (Forward.one_change hp he hc hz b.short b.prefix_cost cu).trans
      (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hi t.pos.1.le)
        (le_add_of_nonneg_right hv)) ht)
  · exact (Forward.one_change hp he hc hz b.short b.prefix_cost cv).trans
      (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hi t.pos.1.le)
        (le_add_of_nonneg_left hu)) ht)

end Stack

end MIPStar.GapFormal.ScalePrice

/-! Dinur/paper/costcoherent.tex eq:coherentcost. The public fields are
the incoming sum and outgoing evaluation, along with a hash of the report. -/
namespace MIPStar.GapFormal.HS
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {ι κ τ θ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype θ]

section
open ScalePrice Real

variable {P F Z H B G : Type} [DecidableEq F] [Fintype Z] [Fintype G]
  (s : P → F) (v : Z → P → F) (ok : G → Bool) (t : G → P)
  {μ : Draw Z} {δ : ℝ}

/-- Fields before appending the hash. -/
def fields (z : Z) (p : P) := (s p,v z p)

/-- Decoder success and a wrong incoming claim. -/
def incoming (x : F) (u : G) := ok u && decide (s (t u) ≠ x)

/-- Additionally, the outgoing claim is correct. -/
def returned (z : Z) (a : F × F) (u : G) :=
  incoming s ok t a.1 u && decide (v z (t u) = a.2)

omit [Fintype G] in
/-- Adding the incoming sum cannot increase the challenge collision probability. -/
theorem Collision.fields (e : Collision μ v δ) :
    Collision μ (HS.fields s v) δ := by
  intro i j h
  refine le_trans (μ.mono ?_) (e i j h)
  intro z
  simp only [HS.fields,Prod.mk.injEq]
  by_cases h' : v z i = v z j <;> simp [h']
  split <;> norm_num

variable [DecidableEq ι] (K : Projectors G ι)

/-- Returning correctly from a different incoming sum requires a collision. -/
theorem Collision.on_return (e : Collision μ v δ) :
    OneHit μ (HS.fields s v)
      (fun z j => BridgeWalsh.select K (returned s v ok t z j))
      (fun i => BridgeWalsh.select K (incoming s ok t (s i))) δ := by
  apply selected_root K (HS.fields s v) (returned s v ok t)
    (fun i => incoming s ok t (s i))
  · intro i w z h
    exact (Bool.and_eq_true _ _ |>.mp h).1
  · intro i w h
    have hp := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h).2
    have he : t w ≠ i := fun hi => hp (congrArg s hi)
    simpa only [returned,HS.fields,h,Bool.true_and,decide_eq_true_eq] using e (t w) i he

variable [Fintype P] [DecidableEq P] [Fintype F] [Fintype H] [Fintype B]
  [DecidableEq B] [DecidableEq κ] {ν : Draw H} {g : H → P → B}
  (C : Projectors P ι) (D : Z × H → Projectors ((F × F) × B) κ)

/-- Projection onto successful outcomes disagreeing with the incoming claim. -/
def early (s : P → F) (ok : G → Bool) (t : G → P) (K : Projectors G ι)
    (a : (F × F) × B) := BridgeWalsh.select K (incoming s ok t a.1.1)

/-- Projection onto successful outcomes with wrong incoming and correct outgoing claims. -/
def repair (s : P → F) (v : Z → P → F) (ok : G → Bool) (t : G → P)
    (K : Projectors G ι) (z : Z) (a : F × F) :=
  BridgeWalsh.select K (returned s v ok t z a)

/-- Root count for distinct report polynomials and a separate bound for the hash are the only two
collision inputs. No condition on how the full measurement depends on either seed. -/
theorem Collision.claims (Y : Matrix κ ι ℂ)
    (hf : Collision μ v W.rootError) (hg : Collision ν g W.collision) :
    √((μ.product ν).E (corrected C D (HS.fields s v) g (repair s v ok t K) Y)) ≤
      √W.rootError*√(prior Y D (μ.product ν) (fun _ => early s ok t K))+
      W.packed*√(lost C Y D (μ.product ν) (jointLabel (HS.fields s v) g)) :=
  (hf.on_return s v ok t K).packed C D Y (hf.fields s v) hg
    (fun _ _ => choose_orth _ _) (fun _ _ => choose_orth _ _)
    (fun _ _ => rfl) (fun _ => choose_orth _ _)

end

/-! In the forward
transfer keep the full projection. Drop its commuting image cut at
the end. -/
section
open Real BridgePath

variable {A : Type} [Fintype A] [DecidableEq ι] [DecidableEq κ]
  (D : Projectors A κ) (C : Projectors A ι) (Y : Matrix κ ι ℂ)

/-- Successful readout cost for each claim of the full measurement. -/
def frame (R : A → Op ι) := ∑ a, sqF (D.E a*Y*R a)

/-- Matching part of a full/prefix comparison on a rectangular vector. -/
def aligned := ∑ a, D.E a*Y*C.E a

/-- A left readout of the aligned matrix selects the matching block. -/
lemma aligned_at (a : A) :
    D.E a*aligned D C Y = D.E a*Y*C.E a := by
  rw [aligned,Matrix.mul_sum,sum_eq_single a]
  · simp only [← Matrix.mul_assoc,D.proj]
  · intro b _ hb
    simp only [← Matrix.mul_assoc,proj_orthogonal D _ _ (Ne.symm hb),Matrix.zero_mul]
  · simp

/-- The alignment error is exactly the disagreement mass. -/
theorem aligned_loss : sqF (Y-aligned D C Y) = wrong D C Y := by
  rw [← resolve_l D (Y-aligned D C Y)]
  have h (a) : dot (D.E a*Y) (D.E a*Y*C.E a) = sqF (D.E a*Y*C.E a) := by
    rw [dot,square_right (orth C a),cycle,← Matrix.mul_assoc]
  simp only [Matrix.mul_sub,aligned_at,diff,h,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,resolve_l,wrong]
  ring

variable {R : A → Op ι} (hr : ∀ a, Orth (R a))
include hr

/-- Changing the state moves the frame norm by at most the Hilbert–Schmidt distance. -/
theorem frame_lip (V : Matrix κ ι ℂ) :
    √(frame D Y R) ≤ √(frame D V R)+√(sqF (V-Y)) := by
  rw [← resolve_l D (V-Y)]
  unfold frame
  refine sum_triangle (fun a => sqF_nn _) (fun a => sqF_nn _) ?_
  intro a
  have e := pay_diff (D.E a*Y*R a) (D.E a*V*R a)
  rw [← Matrix.sub_mul,← Matrix.mul_sub] at e
  refine e.trans ?_
  gcongr
  exact proj_right (hr _) _

/-- Transfer the frame estimate through the full projection and the alignment correction. -/
theorem forward_frame (V : Matrix κ ι ℂ) {Q : Op κ} (hq : Orth Q)
    (hc : ∀ a, D.E a*Q = Q*D.E a) :
    √(frame D V R) ≤
    √(∑ a, sqF (D.E a*Y*C.E a*R a))+√(sqF (V-aligned D C (Q*Y))) := by
  have e := frame_lip D V hr (aligned D C (Q*Y))
  rw [diff,dot_sym,add_comm (sqF (aligned D C (Q*Y))),← diff] at e
  refine e.trans (add_le_add_left (sqrt_le_sqrt ?_) _)
  refine sum_le_sum fun a _ => ?_
  rw [aligned_at,← Matrix.mul_assoc,hc]
  simp only [Matrix.mul_assoc]
  exact proj_left hq _

end

/-! Dinur/paper/costcoherent.tex, conversion from actual tensor readouts
to rectangular matrices. The prefix player acts on the right by transpose (sec:coherent). -/
section
open ScalePrice

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq ι] [DecidableEq κ]
  (P : Projectors A ι) (Q : Projectors A κ)

/-- Transpose each effect to place it on the right of the coefficient matrix. -/
def flipped : Projectors A ι where
  E a := (P.E a)ᵀ
  pos a := (P.pos a).posSemidef.transpose.nonneg
  sum := by rw [← Matrix.transpose_sum,P.sum,transpose_one]
  proj a := by rw [← Matrix.transpose_mul,P.proj]

/-- Transposing the effects commutes with grouping their labels. -/
theorem flipped_coarse [DecidableEq B] (a : A → B) :
    flipped (coarse P a) = coarse (flipped P) a := by
  suffices he : (flipped (coarse P a)).E = (coarse (flipped P) a).E by
    generalize flipped (coarse P a) = X at *
    generalize coarse (flipped P) a = Y at *
    cases X
    cases Y
    simp only [Projectors.mk.injEq]
    exact he
  funext b
  simp only [flipped,coarse,BridgeHybrid.group,BridgeHybrid.part,Matrix.transpose_sum]
  exact sum_congr rfl fun i _ => by split <;> simp

omit [DecidableEq ι] [DecidableEq κ] in
/-- Transposition preserves the Hilbert–Schmidt norm. -/
theorem transpose_sq (Y : Matrix ι κ ℂ) : sqF Yᵀ = sqF Y := by
  change tr (Yᴴᵀ*Yᵀ) = tr (Yᴴ*Y)
  rw [← Matrix.transpose_mul,rotate Yᴴ,tr,Matrix.trace_transpose]
  rfl

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
/-- Reshaping preserves vector differences. -/
lemma rect_sub (u v : ι × κ → ℂ) : rect (u-v) = rect u-rect v := rfl

omit [DecidableEq ι] [DecidableEq κ] in
/-- Express a tensor action as two-sided matrix multiplication. -/
lemma rect_mul (A : Op ι) (B : Op κ) (u : ι × κ → ℂ) :
    rect ((A ⊗ₖ B) *ᵥ u) = A*rect u*Bᵀ :=
  congrArg rect (flat_mul (rect u) A B)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
/-- Reshape a sum by summing coefficient matrices. -/
lemma rect_sum (x : A → ι × κ → ℂ) : rect (∑ a, x a) = ∑ a, rect (x a) := by
  ext i j
  simp only [rect,of_apply,Matrix.sum_apply,Finset.sum_apply]

/-- Projection onto equality of the two readouts. -/
def synchrony : Op (ι × κ) := ∑ a, P.E a ⊗ₖ Q.E a

/-- With Alice on the left, agreement is matrix alignment with transposed right effects. -/
theorem apply_left (u : ι × κ → ℂ) :
    rect (synchrony P Q *ᵥ u) = aligned P (flipped Q) (rect u) := by
  simp only [synchrony,sum_mulVec,rect_sum,rect_mul,aligned,flipped]

/-- With Bob on the left, agreement is alignment of the transposed state. -/
theorem apply_right (u : ι × κ → ℂ) :
    (rect (synchrony P Q *ᵥ u))ᵀ = aligned Q (flipped P) (rect u)ᵀ := by
  simp only [apply_left,aligned,flipped,Matrix.transpose_sum,Matrix.transpose_mul,
    transpose_transpose,Matrix.mul_assoc]

end

/-! Dinur/paper/costcoherent.tex. Move the actual images and the joint
comparison into the two possible rectangular representations (sec:coherent). -/
open Real ScalePrice ScalePrice.Stack
local notation "N₂" => BridgeJoin.sq

variable {A B L : Type} [Fintype A] [Fintype B] [Fintype L] [DecidableEq L]
  [DecidableEq ι] [DecidableEq κ] (P : Lens A ι) (Q : Lens B κ) (f : A → L) (g : B → L)

/-- A grouped readout commutes with its local image cut. -/
lemma commute_cut (a) :
    (coarse P.toProjectors f).E a*P.cut=P.cut*(coarse P.toProjectors f).E a := by
  simp only [coarse,BridgeHybrid.group,BridgeHybrid.part,Matrix.sum_mul,Matrix.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  split
  · exact (P.commute i).symm
  · rw [Matrix.zero_mul,Matrix.mul_zero]

/-- The matching projection is the complement of the summary mismatch. -/
lemma matched :
    1 - Stack.miss (readL P f) (readR Q g) =
      synchrony (coarse P.toProjectors f) (coarse Q.toProjectors g) := by
  rw [Stack.miss,Stack.full,sub_sub_cancel,Stack.paired,synchrony]
  refine sum_congr rfl fun a _ => ?_
  simp only [readL,readR,complete,onLeft,onRight,← mul_kronecker_mul,Matrix.mul_one,
    Matrix.one_mul,coarse]

/-- The left-oriented matrix mismatch equals the vector rejection energy. -/
lemma matched_wrong (u : ι × κ → ℂ) :
    wrong (coarse P.toProjectors f) (flipped (coarse Q.toProjectors g)) (rect u) =
    N₂ (Stack.miss (readL P f) (readR Q g) *ᵥ u) := by
  rw [← aligned_loss,← apply_left,← rect_sub,rect_sq,← matched,
    Matrix.sub_mulVec,one_mulVec,sub_sub_cancel]

/-- The transposed mismatch gives the same rejection energy. -/
lemma matched_wrong' (u : ι × κ → ℂ) :
    wrong (coarse Q.toProjectors g) (flipped (coarse P.toProjectors f)) (rect u)ᵀ =
    N₂ (Stack.miss (readL P f) (readR Q g) *ᵥ u) := by
  rw [← aligned_loss,← apply_right,← Matrix.transpose_sub,transpose_sq,← rect_sub,rect_sq,
    ← matched,Matrix.sub_mulVec,one_mulVec,sub_sub_cancel]

variable {u v : ι × κ → ℂ}

/-- A vector supported on the right needs only the left cut after reshaping. -/
theorem left_only (hv : ((1 : Op ι) ⊗ₖ Q.cut) *ᵥ v = v) :
    rect ((P.cut ⊗ₖ Q.cut) *ᵥ v) = P.cut*rect v := by
  have he : (P.cut ⊗ₖ (1 : Op κ)) *ᵥ v = (P.cut ⊗ₖ Q.cut) *ᵥ v := by
    conv_lhs => rhs; rw [← hv]
    rw [mulVec_mulVec,← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
  rw [← he,rect_mul,transpose_one,Matrix.mul_one]

/-- A vector supported on the left needs only the right cut after transposition. -/
theorem right_only (hu : (P.cut ⊗ₖ (1 : Op κ)) *ᵥ u = u) :
    (rect ((P.cut ⊗ₖ Q.cut) *ᵥ u))ᵀ = Q.cut*(rect u)ᵀ := by
  have he : ((1 : Op ι) ⊗ₖ Q.cut) *ᵥ u = (P.cut ⊗ₖ Q.cut) *ᵥ u := by
    conv_lhs => rhs; rw [← hu]
    rw [mulVec_mulVec,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  rw [← he,rect_mul,Matrix.one_mul,Matrix.transpose_mul,transpose_transpose]

end MIPStar.GapFormal.HS
