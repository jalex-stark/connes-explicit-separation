import Connes.GapFormal.OriginalLeak

/-! Dinur/paper/costweighted.tex eq:bothC. Disintegrate the actual
batch law over the point where a comparison occurs. -/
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
variable [Nonempty B] [DecidableEq B] (p : Draw A) (z : A → B) (k : A → F)
  (r : Draw F)
local notation "U" => (Draw.uniform B)

/-- The point is uniform and its key has the same law at every point. -/
def Lawful := ∀ f : B → F → ℝ,
  p.E (fun x => f (z x) (k x)) = (U).E fun b => r.E (f b)

variable (h : Lawful p z k r)
include h

/-- Recover the integral over one point fiber from the joint law. -/
lemma recover (b : B) (f : F → ℝ) :
    p.E (fun x => if z x = b then f (k x) else 0) = (Fintype.card B : ℝ)⁻¹*r.E f := by
  rw [h (fun i j => if i = b then f j else 0)]
  rw [Draw.E,Finset.sum_eq_single b]
  · simp only [if_true,Draw.uniform]
  · intro i _ e
    simp only [if_neg e,r.const,mul_zero]
  · simp

/-- Posterior on all sampling data at the given point. -/
def givenAt (b : B) : Draw A where
  w x := (Fintype.card B : ℝ)*p.w x*(if z x = b then 1 else 0)
  pos x := mul_nonneg (mul_nonneg (by positivity) (p.pos x)) (by split <;> norm_num)
  total := by
    simp only [mul_assoc,← Finset.mul_sum]
    change (Fintype.card B : ℝ)*p.E (fun x => if z x = b then 1 else 0) = 1
    rw [recover p z k r h b (fun _ => 1),r.const,mul_one,mul_inv_cancel₀]
    positivity

/-- Conditioning on a point preserves the key distribution. -/
lemma key_law (b : B) (f : F → ℝ) :
    (givenAt p z k r h b).E (fun x => f (k x)) = r.E f := by
  have e := recover p z k r h b f
  have l : (Fintype.card B : ℝ) ≠ 0 := by positivity
  simp only [givenAt,Draw.E,mul_assoc,ite_mul,one_mul,zero_mul,← Finset.mul_sum]
  rw [Draw.E] at e
  rw [e,← mul_assoc,mul_inv_cancel₀ l,one_mul]
  rfl

/-- Averaging the conditional laws recovers the original distribution. -/
lemma reconstruct (f : B → A → ℝ) :
    (U).E (fun b => (givenAt p z k r h b).E (f b)) = p.E fun x => f (z x) x := by
  have l : (Fintype.card B : ℝ) ≠ 0 := by positivity
  simp only [Draw.E,givenAt,Draw.uniform,Finset.mul_sum,← mul_assoc,inv_mul_cancel_left₀ l]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (z x)]
  · simp
  · intro b _ e; simp [Ne.symm e]
  · simp

end

/-! Dinur/paper/costweighted.tex. Lift rules for expectations to
complex matrix averages without operator-valued conditioning axioms (sec:weighted). -/
section
variable {F A B ι κ : Type} [Fintype F] [Fintype A] [Fintype B]
variable (p : Draw A) (R : A → Op ι)

/-- Real part of an entry of a matrix mean. -/
lemma m_re (i j : ι) : ((mix p.w R) i j).re = p.E (fun a => (R a i j).re) := by
  simp [mix,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,Draw.E]

/-- Imaginary part of an entry of a matrix mean. -/
lemma m_im (i j : ι) : ((mix p.w R) i j).im = p.E (fun a => (R a i j).im) := by
  simp [mix,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,Draw.E]

/-- Average over a dependent draw by iterated matrix averages. -/
lemma m_bind (q : A → Draw B) (T : B → Op ι) :
    mix (p.bind q).w T = mix p.w fun a => mix (q a).w T := by
  ext i j; apply Complex.ext
  · simp only [m_re,Draw.bind_E]
  · simp only [m_im,Draw.bind_E]

/-- Write a product expectation as two successive matrix averages. -/
lemma m_product (q : Draw B) (T : A × B → Op ι) :
    mix (p.product q).w T = mix p.w fun a => mix q.w fun b => T (a,b) := by
  ext i j; apply Complex.ext
  · simp only [m_re,Draw.product_E]
  · simp only [m_im,Draw.product_E]

/-- Pull a matrix expectation back along a map. -/
lemma m_map (f : A → B) (T : B → Op ι) :
    mix (p.map f).w T = mix p.w fun a => T (f a) := by
  ext i j; apply Complex.ext
  · simp only [m_re,Draw.map_E]
  · simp only [m_im,Draw.map_E]

variable [Nonempty B] [DecidableEq B] (z : A → B) (k : A → F) (r : Draw F)

/-- Recover a joint matrix mean from the conditional laws at each point. -/
lemma m_cond (h : Lawful p z k r) (T : B → A → Op ι) :
    mix (Draw.uniform B).w (fun b => mix (givenAt p z k r h b).w (T b)) =
    mix p.w fun a => T (z a) a := by
  ext i j; apply Complex.ext
  · simp only [m_re]
    exact reconstruct p z k r h (fun b a => (T b a i j).re)
  · simp only [m_im]
    exact reconstruct p z k r h (fun b a => (T b a i j).im)

end

/-! Rewrite the batch
agreement in terms of the primary mean and one remote output. -/
variable {F A B ι κ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]

section
variable [DecidableEq ι] (S : Scan F ι) (f : Fin 12 → Point F)
  (k : Fin 12 → FunctionSet F) (Q : Projectors Digest ι)
local notation "U₁₂" => (Draw.uniform (Fin 12))

/-- Restrict a full report to the specified slot. -/
def slotView (i : Fin 12) := HS.coarse Q (fun b => b i)

/-- Express report agreement as a sum over the fine letters. -/
lemma agree (P : Projectors F ι) (i : Fin 12) (j : FunctionSet F) :
    ∑ b, (HS.coarse P j).E (b i)*Q.E b =
    ∑ a, P.E a * (slotView Q i).E (j a) := by
  simp only [slotView,HS.coarse,BridgeHybrid.group,BridgeHybrid.part,
    Matrix.sum_mul,Matrix.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases h : j a = b i <;> simp [h,eq_comm]

/-- Express the hidden slot error as one minus the agreement. -/
lemma on_slot (i : Fin 12) (w : Line F) :
    ∑ b, err (S.firstP f k) Prod.fst Q b (i,w) =
    1 - ∑ a, (S.P (f i) w).E a * (slotView Q i).E (k i a) := by
  simp only [err,wrong,Leakage.right,Function.comp_apply,Scan.firstP,Matrix.sub_mul,Matrix.one_mul,
    sum_sub_distrib,Q.sum,agree Q]

/-- Agreement of a mean point measurement with a hashed report. -/
def score (x : Point F) (j : FunctionSet F) (V : Projectors Seven ι) :=
  ∑ a, (S.M x).E a * V.E (j a)

/-- Batch loss equals one minus mean agreement over the slots. -/
lemma loss_as_score :
    S.loss f k Q = 1 - mix (U₁₂).w (fun i => score S (f i) (k i) (slotView Q i)) := by
  rw [Scan.loss,penalty,mix_sum,Scan.hidden,m_bind]
  simp only [m_map,on_slot,m_sub,m_const]
  simp only [score,Scan.M,Leakage.avg,m_sum,m_right]

end

/-! Instead of sampling
balanced signs, use their covariance projection on the seven-bit space. -/
section
variable (v : F → ι → ℂ) (k : FunctionSet F) (u : ι → ℂ)

/-- Compute the sum of squares after subtracting the mean. -/
lemma center_cost (x : Seven → ι → ℂ) :
    ∑ d, N₂ (x d - chi • ∑ e, x e) = (∑ d, N₂ (x d)) - chi*N₂ (∑ d, x d) := by
  simp only [sq_sub,sq_scale,ip_smul_r,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,← Finset.mul_sum,← ip_sum_left,ip_self]
  norm_num only [chi]
  ring

omit [Fintype ι] in
/-- Grouping by hash output preserves the sum. -/
lemma gather_all : ∑ d, gather k v d = ∑ a, v a := by
  unfold gather
  rw [sum_comm]
  simp

/-- Test the centered groups against a family of zero sum. -/
lemma cross_gather (x : Seven → ι → ℂ) (h : ∑ d, x d = 0) :
    ∑ d, ip (gather k v d - chi • ∑ a, v a) (x d) =
    ∑ a, ip (v a) (x (k a)) := by
  simp only [ip_sub_l,sum_sub_distrib,← ip_sum_r,h,iz,sub_zero]
  simp only [gather,ip_sum_left]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single (k i)]
  · rw [if_pos rfl]
  · intro j _ hj; rw [if_neg (Ne.symm hj),zi]
  · simp

variable [DecidableEq ι] (V : Projectors Seven ι)
/-- Subtract the uniform share of the identity from a projector. -/
def centered (d : Seven) := V.E d - chi • (1 : Op ι)

/-- Apply a centered outcome operator to a vector. -/
lemma ctr_apply (d : Seven) :
    centered V d *ᵥ u = V.E d *ᵥ u - chi • u := by
  rw [centered,sub_mulVec,smul_mulVec,one_mulVec]

/-- Centered outcomes sum to zero on each vector. -/
lemma ctr_zero : ∑ d, centered V d *ᵥ u = 0 := by
  simp only [ctr_apply,sum_sub_distrib,← sum_mulVec,V.sum,one_mulVec,sum_const,card_univ,
    Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  norm_num [chi]

/-- The centered projective outcomes retain a fixed fraction of the squared norm. -/
lemma ctr_cost : ∑ d, N₂ (centered V d *ᵥ u) = (1-chi)*N₂ u := by
  have h := center_cost (fun d => V.E d *ᵥ u)
  rw [← sum_mulVec,V.sum,one_mulVec,Leakage.resolve] at h
  simp only [ctr_apply,h,sub_mul,one_mul]

end

/-! Bessel inequality in the
space of centered hash outcomes for the opposite batch projections. -/
section
variable [DecidableEq ι] (p : Draw A) (k : A → FunctionSet F)
  (V : A → Projectors Seven ι) (m : Masks F)
  (law : ∀ f, p.E (fun x => f (k x)) = m.random.E f)

/-- Average the centered outcome matching a letter and normalize. -/
def Rj (a : F) := (1-chi)⁻¹ • mix p.w fun x => centered (V x) (k x a)

omit [Fintype F] in
/-- The normalized centered readout is Hermitian. -/
lemma Rj_star (a : F) : (Rj p k V a)ᴴ = Rj p k V a := by
  simp only [Rj,mix,centered,conjTranspose_smul,star_trivial,conjTranspose_sum,
    conjTranspose_sub,conjTranspose_one,(HS.orth _ _).star]

variable (u : ι → ℂ) (v : F → ι → ℂ)

/-- Compare a centered cross term with the two sums of squares. -/
lemma local_cost (j : FunctionSet F) (D : Projectors Seven ι) :
    2*(∑ a, ip (v a) (centered D (j a) *ᵥ u)) ≤
    ((∑ d, N₂ (gather j v d)) - chi*N₂ (∑ a, v a)) + (1-chi)*N₂ u := by
  have h : 0 ≤ ∑ d, N₂ ((gather j v d - chi • ∑ a, v a) - centered D d *ᵥ u) :=
    sum_nonneg fun _ _ => sq_nonnegative _
  have hc := center_cost (gather j v)
  rw [gather_all] at hc
  simp_rw [sq_sub (gather j v _ - _) (centered D _ *ᵥ u)] at h
  rw [sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,hc,ctr_cost,
    cross_gather v j _ (ctr_zero u D)] at h
  exact sub_nonneg.mp h

omit [Fintype F] in
/-- Express the averaged cross term through the normalized readout. -/
lemma cross_j (a : F) :
    p.E (fun x => ip (v a) (centered (V x) (k x a) *ᵥ u)) =
    (1-chi)*ip (v a) (Rj p k V a *ᵥ u) := by
  rw [Rj,smul_mulVec,ip_smul_r,m_ip,← mul_assoc,mul_inv_cancel₀,one_mul]
  norm_num [chi]

include law in
omit [DecidableEq ι] in
/-- Evaluate the second moment of sums grouped by a random hash. -/
lemma centered_moment :
    p.E (fun x => ∑ d, N₂ (gather (k x) v d)) =
    (1-chi)*(∑ a, N₂ (v a)) + chi*N₂ (∑ a, v a) := by
  rw [law (fun j => ∑ d, N₂ (gather j v d))]
  simp only [Masks.random,Draw.bind_E,Leakage.second,Draw.const]

include law in
/-- Bound the sum of the normalized readout energies by the input energy. -/
theorem bessel :
    ∑ a, N₂ (Rj p k V a *ᵥ u) ≤ N₂ u := by
  let w (a : F) := Rj p k V a *ᵥ u
  have e := p.mono fun x => local_cost u w (k x) (V x)
  rw [p.scale,p.sum,p.add,p.sub,p.const,p.const,centered_moment p k m law w] at e
  simp only [cross_j p k V u w] at e
  simp only [w,ip_self,← Finset.mul_sum] at e
  norm_num only [chi] at e
  linarith only [e]

end

/-! A remote view assigns one
Hermitian contraction per possible first-party letter at the hidden point. -/
section
variable [DecidableEq ι] [Nonempty F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))

section

/-- Assign an operator to each point and candidate letter. -/
abbrev View (F ι : Type) := Point F → F → Op ι
variable (R : View F ι)

/-- Commutation with all primary line outcomes. -/
def side (D : Op ι) := ∀ z w a, Commute D ((S.P z w).E a)

/-- Hermitian remote coefficients with bounded sum of squares. -/
structure Valid : Prop where
  herm : ∀ z a, (R z a)ᴴ = R z a
  bound : ∀ z, ∑ a, (R z a)^2 ≤ 1
  remote : ∀ z a, side S (R z a)

/-- Agreement operator of the primary measurement and a remote view. -/
def valueOp :=
  mix (Pts).w fun z => ∑ a, (S.M z).E a * R z a

/-- Deficit in the mean sum of squared remote operators. -/
def variance := 1 - mix (Pts).w fun z => ∑ a, (R z a)^2

omit [DecidableEq ι] in
/-- Commutation passes to a finite sum. -/
lemma sum_commutes (D : Op ι) (T : A → Op ι) (h : ∀ i, Commute D (T i)) :
    Commute D (∑ i, T i) := by
  unfold Commute SemiconjBy
  rw [Matrix.mul_sum,Matrix.sum_mul]
  exact sum_congr rfl fun i _ => (h i).eq

omit [Nonempty F] in
/-- A remote operator commutes with each averaged point effect. -/
lemma mean_comm {D : Op ι} (h : side S D) (z : Point F) (a : F) :
    Commute D ((S.M z).E a) := mix_comm (S.lines z) _ fun w => h z w a

omit [Nonempty F] in
/-- Each averaged point effect is Hermitian. -/
lemma mean_star (z : Point F) (a : F) : ((S.M z).E a)ᴴ = (S.M z).E a :=
  ((S.M z).posSemidef a).isHermitian.eq

namespace Valid
variable {S R} (h : Valid S R)
include h

/-- Agreement with a valid view is Hermitian. -/
lemma value_star : (valueOp S R)ᴴ = valueOp S R := by
  apply m_herm
  intro z
  rw [conjTranspose_sum]
  exact sum_congr rfl fun a _ => by
    rw [conjTranspose_mul,h.herm,mean_star,(mean_comm S (h.remote z a) z a).eq]

/-- The variance of a valid view is positive semidefinite. -/
lemma var_pos : 0 ≤ variance R :=
  sub_nonneg.mpr (mix_le (Pts).pos (Pts).total _ h.bound)

/-- The variance of a valid view is bounded by the identity. -/
lemma var_le : variance R ≤ 1 := by
  unfold variance
  refine sub_le_self _ (mix_nn (Pts).pos _ fun z => sum_nonneg fun a _ => ?_)
  exact Channel.sq_pos (h.herm z a)

/-- The variance commutes with all primary line outcomes. -/
lemma var_remote : side S (variance R) := by
  intro z w a
  apply Commute.symm
  refine (Commute.one_right _).sub_right (mix_comm (Pts) _ fun x => ?_)
  exact sum_commutes _ _ fun c => ((h.remote x c z w a).symm).pow_right 2

end Valid

end

/-! The primary opposite
view is the mean field POVM. Its agreement is a positive contraction. -/
variable (D : Scan F ι)

/-- Require the two families of line projectors to commute. -/
def Oppose := ∀ z w a, side S ((D.P z w).E a)
/-- Use the opposite mean point measurement as a view. -/
def primary : View F ι := fun z => (D.M z).E

omit [Nonempty F] in
/-- A mean point effect is positive. -/
lemma mean_pos (z : Point F) (a : F) : 0 ≤ (S.M z).E a :=
  ((S.M z).posSemidef a).nonneg

omit [Nonempty F] in
/-- A mean point effect is at most the identity. -/
lemma mean_le (z : Point F) (a : F) : (S.M z).E a ≤ 1 := by
  rw [← (S.M z).sum_eq_one]
  exact single_le_sum (f:=(S.M z).E) (fun a _ => mean_pos S z a) (mem_univ _)

omit [Nonempty F] in
/-- The squared mean point effects sum to at most the identity. -/
lemma mean_sq (z : Point F) : ∑ a, ((S.M z).E a)^2 ≤ 1 :=
  (sum_le_sum fun a _ => sq_contr (mean_pos S z a) (mean_le S z a)).trans_eq
    (S.M z).sum_eq_one

variable (h : Oppose S D)
include h

omit [Nonempty F] in
/-- Commuting line families give a valid primary view. -/
lemma main_valid : Valid S (primary D) where
  herm := mean_star D
  bound := mean_sq D
  remote z a y w c :=
    (mix_comm (D.lines z) (fun v => (D.P z v).E a)
      (fun v => (h z v a y w c).symm)).symm

/-- Primary agreement is positive. -/
theorem main_pos : 0 ≤ valueOp S (primary D) := by
  unfold valueOp
  refine mix_nn (Pts).pos _ fun z => sum_nonneg fun a _ => ?_
  exact (mean_comm S ((main_valid S D h).remote z a) z a).symm.mul_nonneg
    (mean_pos S z a) (mean_pos D z a)

/-- Primary agreement is at most the identity. -/
theorem main_le : valueOp S (primary D) ≤ 1 := by
  unfold valueOp
  refine mix_le (Pts).pos (Pts).total _ fun z => ?_
  refine (sum_le_sum ?_).trans_eq (S.M z).sum_eq_one
  intro a _
  have hc := (mean_comm S ((main_valid S D h).remote z a) z a).symm
  have e := ((Commute.one_right _).sub_right hc).mul_nonneg (mean_pos S z a)
    (sub_nonneg.mpr (mean_le D z a))
  rw [Matrix.mul_sub,Matrix.mul_one] at e
  exact sub_nonneg.mp e

end

/-! Construct the remote
batch view on the true law conditional on the hidden point. -/
section
variable [DecidableEq ι] (p : Draw A) (k : A → FunctionSet F)
  (V : A → Projectors Seven ι) (m : Masks F)
  (law : ∀ f, p.E (fun x => f (k x)) = m.random.E f)

include law in
/-- The centered readout satisfies the operator sum of squares bound. -/
lemma Rj_bound : ∑ a, (Rj p k V a)^2 ≤ 1 := by
  have e (a : F) := Rj_star p k V a
  apply form_le (by simp only [conjTranspose_sum,conjTranspose_pow,e]) conjTranspose_one
  intro u
  rw [sum_mulVec,ip_sum_r,one_mulVec,ip_self]
  exact (sum_congr rfl fun a _ => form_sq (e a) u).le.trans (bessel p k V m law u)

omit [Fintype F] in
/-- A common commuting operator commutes with the centered readout. -/
lemma Rj_comm {D : Op ι} (h : ∀ x c, Commute D ((V x).E c)) (a : F) :
    Commute D (Rj p k V a) := by
  have g (x : A) : Commute D (centered (V x) (k x a)) := by
    unfold Commute SemiconjBy centered
    rw [Matrix.mul_sub,Matrix.sub_mul,(h x _).eq,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_one,Matrix.one_mul]
  unfold Commute SemiconjBy Rj
  rw [Matrix.mul_smul,Matrix.smul_mul,(mix_comm p _ g).eq]

/-- Conditional centered readouts form a valid view. -/
lemma view_valid (S : Scan F ι) (q : Point F → Draw A)
    (h : ∀ x d, side S ((V x).E d))
    (law : ∀ z f, (q z).E (fun x => f (k x)) = m.random.E f) :
    Valid S (fun z => Rj (q z) k V) where
  herm z a := Rj_star (q z) k V a
  bound z := Rj_bound (q z) k V m (law z)
  remote z a y w c := (Rj_comm (q z) k V
    (D:=(S.P y w).E c) (fun x d => (h x d y w c).symm) a).symm

namespace BatchView
open Curve
variable [Field F] (b : Codes.Bundle F)
  (Q : Batch F → Projectors Digest ι) (h : m.Fits b)

/-- A batch paired with its hidden slot index. -/
abbrev Sample (F : Type) := Batch F × Fin 12
/-- Draw an actual batch and an independent uniform slot. -/
def draw := (bunch F b.law).product (Draw.uniform (Fin 12))
/-- Point tested at the sampled slot. -/
def point (x : Sample F) := member b.slots x.1 x.2
/-- Hash function applied at the sampled slot. -/
def key (x : Sample F) := b.hash x.1.2.2 x.2
/-- Measurement of the sampled slot of the report. -/
def report (x : Sample F) := slotView (Q x.1) x.2

include h in
/-- The hidden point and its hash have the required product law. -/
lemma conditionalLaw : Lawful (draw b) (point b) (key b) m.random := by
  intro f
  rw [draw,Draw.product_E]
  exact Hash.marginal b m h f

/-- Condition the batch and slot on the point being tested. -/
def posterior (z : Point F) := givenAt (draw b) (point b) (key b) m.random (conditionalLaw m b h) z

/-- Build the batch view from the conditional centered readouts. -/
def view : View F ι := fun z => Rj (posterior m b h z) (key b) (report Q)

set_option maxHeartbeats 180000 in
omit [Field F] in
/-- Slot measurement effects commute with the primary line outcomes. -/
lemma slot_side (S : Scan F ι) (g : ∀ t, S.free (Q t)) (x : Sample F) (d : Seven) :
    side S ((report Q x).E d) := by
  intro y w c
  exact (coarse_comm (fun v : Digest => v x.2) (Q x.1)
    (D:=(S.P y w).E c) (fun u => (g x.1 u y w c).symm) d).symm

set_option maxHeartbeats 200000 in
/-- The actual batch gives a valid remote view. -/
theorem valid (S : Scan F ι) (g : ∀ t, S.free (Q t)) :
    Valid S (view m b Q h) := by
  unfold view
  exact view_valid (key b) (report Q) m S (posterior m b h) (slot_side Q S g)
    (key_law (draw b) (point b) (key b) m.random (conditionalLaw m b h))

end BatchView

end

/-! The batch view represents exactly
the normalized agreement (B_h − χ I)/(1−χ) on the averaged field data (sec:weighted). -/
namespace BatchView
open Curve

variable [Field F] [DecidableEq ι] (m : Masks F) (b : Codes.Bundle F)
  (Q : Batch F → Projectors Digest ι) (h : m.Fits b) (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))

/-- Agreement at a specified point using the sampled key and slot. -/
def hitScore (x : Point F) (a : Sample F) :=
  score S x (key b a) (report Q a)

/-- Recover batch failure from agreement at the sampled point. -/
lemma actual :
    S.miss b Q = 1 - mix (draw b).w (fun a => hitScore b Q S (point b a) a) := by
  rw [Scan.miss,draw,m_product,← m_const (bunch F b.law) (1 : Op ι),← m_sub]
  exact m_cong _ fun t => loss_as_score S (member b.slots t) (b.hash t.2.2) (Q t)

omit [Field F] in
/-- Centering the hashed outcome subtracts the same constant from agreement. -/
lemma adjust (D : POVM F ι) (k : FunctionSet F) (V : Projectors Seven ι) :
    ∑ a, D.E a * centered V (k a) =
    (∑ a, D.E a * V.E (k a)) - chi • (1 : Op ι) := by
  simp only [centered,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,sum_sub_distrib,
    ← Finset.smul_sum,D.sum_eq_one]

/-- Average the centered agreement conditional on the point. -/
lemma compare (z : Point F) :
    ∑ a, (S.M z).E a * view m b Q h z a =
    (1-chi)⁻¹ • (mix (posterior m b h z).w (hitScore b Q S z) - chi • (1 : Op ι)) := by
  simp only [view,Rj,Matrix.mul_smul,← Finset.smul_sum,← m_left,← m_sum,
    adjust,m_sub,m_const]
  rfl

/-- Compute the batch agreement operator from the true batch failure effect. -/
theorem normalized :
    valueOp S (view m b Q h) = 1 - (1-chi)⁻¹ • S.miss b Q := by
  have e := m_cond (draw b) (point b) (key b) m.random (conditionalLaw m b h)
    (hitScore b Q S)
  simp only [valueOp,compare,m_scale,m_sub,m_const,actual,posterior,e]
  have g (X : Op ι) :
      (1-chi)⁻¹ • (X - chi • (1 : Op ι)) = 1 - (1-chi)⁻¹ • ((1 : Op ι)-X) := by
    rw [smul_sub,smul_sub,smul_smul]
    norm_num [chi]
    module
  exact g _

end BatchView

end Channel
end MIPStar.GapFormal.ScalePrice
