import Connes.GapFormal.TileBound

/-! costshift.tex. Real spectral multipliers for a finite PVM (sec:freegame). -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Travel
open Signal (Draw)
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open BridgeWalsh (ip ip_self ip_sum_r ip_smul_r ip_adj ip_adj' sq_scale sq_sub sq_unit)
open BridgeHybrid (group part part_mul)
open Matrix Finset Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
local notation "N₂" => BridgeJoin.sq
local notation "U" => Draw.uniform
open BridgeJoin (sq_nonnegative)

section
variable {A B ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    (M : Projectors A ι) (f g : A → ℝ) (v : ι → ℂ)

/-- A diagonal multiplier, also used with the zero coefficients outside one question. -/
def diag := ∑ a, f a • M.E a

/-- Right multiplication by an outcome evaluates the diagonal coefficient. -/
lemma diag_apply (a : A) : diag M f * M.E a = f a • M.E a := by
  rw [diag,Matrix.sum_mul,sum_eq_single a,Matrix.smul_mul,M.proj]
  · intro b _ h
    rw [Matrix.smul_mul,proj_orthogonal _ _ _ h,smul_zero]
  simp

/-- Real diagonal coefficients give a Hermitian operator. -/
lemma herm : (diag M f)ᴴ = diag M f := by
  simp only [diag,conjTranspose_sum,conjTranspose_smul,star_trivial,proj_star]

/-- Left multiplication by an outcome evaluates the diagonal coefficient. -/
lemma apply_diag (a : A) : M.E a * diag M f = f a • M.E a := by
  have h := congrArg Matrix.conjTranspose (diag_apply M f a)
  simpa only [conjTranspose_mul,proj_star,herm,conjTranspose_smul,star_trivial] using h

/-- Products of diagonal operators multiply their coefficients. -/
lemma diag_mul : diag M f * diag M g = diag M (fun a => f a*g a) := by
  change diag M f * (∑ a, g a • M.E a) = _
  rw [Matrix.mul_sum]
  conv_rhs => rw [diag]
  exact sum_congr rfl fun a _ => by rw [Matrix.mul_smul,diag_apply,smul_smul,mul_comm]

/-- Subtraction of coefficients gives subtraction of diagonal operators. -/
lemma diag_sub : diag M (fun a => f a - g a) = diag M f - diag M g := by
  simp only [diag,sub_smul,sum_sub_distrib]

/-- A common scalar factors out of the diagonal operator. -/
lemma diag_scale (x : ℝ) : diag M (fun a => x*f a) = x • diag M f := by
  simp only [diag,Finset.smul_sum,smul_smul]

/-- Constant unit coefficients give the identity. -/
lemma diag_one : diag M (fun _ => 1) = 1 := by simp only [diag,one_smul,M.sum]

/-- Projected squared norm equals the projector's quadratic form. -/
lemma sq_proj (a : A) : N₂ (M.E a *ᵥ v) = ip v (M.E a *ᵥ v) := by
  rw [← ip_self,ip_adj,proj_star,mulVec_mulVec,M.proj]

/-- The outcome squared norms sum to the input squared norm. -/
lemma total : ∑ a, N₂ (M.E a *ᵥ v) = N₂ v := by
  simp only [sq_proj,← ip_sum_r,← sum_mulVec,M.sum,one_mulVec,ip_self]

/-- Compute the squared norm of the diagonal action by summing the outcome weights. -/
lemma diag_sq : N₂ (diag M f *ᵥ v) = ∑ a, (f a)^2 * N₂ (M.E a *ᵥ v) := by
  rw [← ip_self,ip_adj,herm,mulVec_mulVec,diag_mul,diag,sum_mulVec,ip_sum_r]
  simp only [Matrix.smul_mulVec,ip_smul_r,sq_proj,pow_two]

end

/-! Quadratic charges and mixed counting and uniform averages (sec:freegame). -/
section
variable {ι A X : Type} [Fintype ι] [Fintype A] [Fintype X]

/-- The zero vector has zero energy. -/
lemma zero : N₂ (0 : ι → ℂ) = 0 := by simp [BridgeJoin.sq]

/-- Distance to zero is the root squared norm. -/
lemma chord_zero (x : ι → ℂ) : chord x 0 = √(N₂ x) := by rw [chord,sub_zero]

/-- Bound a squared difference by the square of the sum of norms. -/
lemma diff (x y : ι → ℂ) : N₂ (x-y) ≤ (√(N₂ x)+√(N₂ y))^2 := by
  rw [← chord_sq]
  apply pow_le_pow_left₀ (chord_nn _ _)
  simpa only [chord_symm (0 : ι → ℂ) y,chord_zero] using chord_triangle x 0 y

/-- Pay twice each squared norm for a difference. -/
lemma double (x y : ι → ℂ) : N₂ (x-y) ≤ 2*N₂ x+2*N₂ y := by
  have k := diff x y
  linarith only [k,sq_nonneg (√(N₂ x)-√(N₂ y)),
    sq_sqrt (sq_nonnegative x),sq_sqrt (sq_nonnegative y)]

/-- Bound a three-term squared difference with the chosen coefficients. -/
lemma triple (x y z : ι → ℂ) : N₂ (x-y-z) ≤ 4*N₂ x+4*N₂ y+2*N₂ z := by
  linarith only [double x y,double (x-y) z]

/-- Insert an intermediate vector in a squared norm estimate. -/
lemma split (x y : ι → ℂ) : N₂ x ≤ (√(N₂ (x-y))+√(N₂ y))^2 := by
  have k := chord_triangle x y 0
  rw [chord_zero,chord_zero] at k
  exact (sqrt_le_iff.mp k).2

/-- Apply the triangle inequality with counting measure inside the average. -/
lemma average (p : Draw X) (f g : X → A → ι → ℂ) :
    √(p.E (fun x => ∑ a, N₂ (f x a))) ≤
    √(p.E (fun x => ∑ a, N₂ (f x a - g x a))) + √(p.E (fun x => ∑ a, N₂ (g x a))) := by
  refine p.triangle (fun _ => sum_nonneg fun _ _ => sq_nonnegative _)
    (fun _ => sum_nonneg fun _ _ => sq_nonnegative _) fun x => ?_
  exact (sqrt_le_iff.mp (Signal.sum_triangle (fun a => sq_nonnegative (f x a - g x a))
    (fun a => sq_nonnegative (g x a)) (fun a => split (f x a) (g x a)))).2

end

/-! costshift.tex, eq:jointloss. Interface for the three seed blocks. -/
section

/-- The three restricted readouts determine the phase, and the full block determines the
reference restriction given the reported prefix. All labels can use padding. -/
structure Scheme (Q V : Type) [AddCommGroup V] where
  mark : Q → V → V → Bool
  linear : ∀ q u, Parity (mark q u)
  test : Fin 3 → Q × V → Q × V
  ref : Fin 3 → Q × V → Q × V
  block : Fin 3 → V → V
  bad : Fin 3 → V → Q × V → Bool
  combine : ∀ z u, (∀ i, bad i u (test i z) = false) → mark z.1 u = mark z.1 z.2
  agree : ∀ i z u, block i u = block i z.2 → bad i u (ref i z) = false

variable {Q V : Type} [AddCommGroup V] [Fintype V] (K : Scheme Q V)
local notation "Z" => Q × V

/-- Sign determined by the scheme's parity. -/
def sign (q : Q) (u k : V) := sgn (K.mark q u k)

omit [Fintype V] in
/-- Every sign has square one. -/
lemma sign_sq (q : Q) (u k : V) : (sign K q u k)^2 = 1 := by
  unfold sign sgn
  split <;> norm_num

/-- Two parity signs have nonnegative mean product. -/
lemma cross (q : Q) (u w : V) :
    0 ≤ (U V).E (fun k => sign K q u k * sign K q w k) := by
  simp only [sign,← sgn_xor,Incidence.frequency_mean]
  have h : freq (U V).w (fun k => K.mark q u k ^^ K.mark q w k) ≤ 1/2 :=
    parity_le_half ((K.linear q u).xor (K.linear q w))
  linarith only [h]

/-- The mean squared sign difference is at most two. -/
lemma sign_diff (q : Q) (u w : V) :
    (U V).E (fun k => (sign K q u k - sign K q w k)^2) ≤ 2 := by
  simp only [sub_sq,sign_sq,mul_assoc,Draw.add,Draw.sub,Draw.const,Draw.scale]
  linarith only [cross K q u w]

/-- Price the signed midpoint discrepancy by five fourths. -/
lemma sign_mid (q : Q) (u w : V) :
    (U V).E (fun k => (sign K q u k - sign K q w k * (1/2))^2) ≤ 5/4 := by
  have e : ∀ x y : ℝ, (x-y*(1/2))^2 = x^2-x*y+y^2/4 := by intros; ring
  simp only [e,sign_sq,Draw.add,Draw.sub,Draw.const]
  linarith only [cross K q u w]

/-- Select a disagreeing test block when one exists. -/
def pick (z : Z) (u : V) : Fin 3 :=
  if h : ∃ i, K.bad i u (K.test i z) then h.choose else 0

omit [Fintype V] in
/-- When the selected block passes the two parity functions agree. -/
lemma picked (z : Z) (u : V) (h : K.bad (pick K z u) u (K.test (pick K z u) z) ≠ true) :
    sign K z.1 u = sign K z.1 z.2 := by
  suffices hh : ∀ i, K.bad i u (K.test i z) = false from by
    funext k
    simp only [sign,K.combine z u hh]
  intro i
  by_contra! he
  have hx : ∃ i, K.bad i u (K.test i z) := ⟨i,by simpa using he⟩
  rw [pick,dif_pos hx] at h
  exact h hx.choose_spec

end

/-! Midpoint identity for any coarse measurement (sec:freegame). -/
section
variable {A B ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    (M : Projectors A ι) (v : ι → ℂ)
variable [DecidableEq B] (f : A → B)

/-- Write a grouped outcome as a diagonal indicator. -/
lemma part_diag (b : B) : BridgeHybrid.part M f b = diag M (fun a => if f a = b then 1 else 0) := by
  unfold BridgeHybrid.part diag
  refine sum_congr rfl fun a _ => ?_
  by_cases h : f a = b <;> simp [h]

/-- Evaluate its squared norm by summing matching atoms. -/
lemma part_sq (b : B) : N₂ (BridgeHybrid.part M f b *ᵥ v) =
    ∑ a, if f a = b then N₂ (M.E a *ᵥ v) else 0 := by
  rw [part_diag,diag_sq]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : f a = b <;> simp [h]

variable [DecidableEq A] (z : A)

/-- The squared error on all outcomes except one. -/
def other := ∑ a, if a = z then 0 else N₂ (M.E a *ᵥ v)

/-- Probability mass outside a chosen outcome is nonnegative. -/
lemma other_nn : 0 ≤ other M v z := by
  exact sum_nonneg fun _ _ => by split; exact le_rfl; exact sq_nonnegative _

/-- Coefficient one at the chosen outcome and one half elsewhere. -/
def mid (z a : A) : ℝ := if a = z then 1 else 1/2
/-- Diagonal operator of the midpoint coefficients. -/
def center := diag M (mid z)

/-- The squared distance from a matching group to the midpoint is a quarter of the outside mass. -/
lemma midway :
    N₂ ((BridgeHybrid.part M f (f z) - center M z) *ᵥ v) = other M v z/4 := by
  rw [part_diag,center,← diag_sub,diag_sq,other,Finset.sum_div]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : a = z
  · subst a
    simp [mid]
  simp only [mid,if_neg h]
  split <;> ring

omit [DecidableEq A] in
/-- Compute grouped outside mass by summing the original missed outcomes. -/
lemma missed [Fintype B] (b : B) :
    other (group M f) v b = ∑ a, if f a = b then 0 else N₂ (M.E a *ᵥ v) := by
  unfold other
  simp only [group,part_sq]
  simp_rw [Finset.ite_zero_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single (f a)]
  · simp
  · intro i _ h
    simp only [if_neg (Ne.symm h),ite_self]
  simp

end

/-! Translation, signed component, and outside-question charge (sec:freegame). -/
local notation "coarse" => BridgeHybrid.part

variable {Q V : Type} [AddCommGroup V] [Fintype V] (K : Scheme Q V)
local notation "Z" => Q × V

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Fintype Q] [DecidableEq Q]
    [DecidableEq V] (J : Projectors (Q × V) ι) (X : Projectors V ι) (v : ι → ℂ)
    (z : Q × V)

section

/-- Translation selected by the question and the private shift tape. -/
def walk (q : Q) (k : V) := obs X (fun u => K.mark q u k)
/-- Character coefficient supported on one question. -/
def coeff (q : Q) (k : V) (a : Z) := if a.1 = q then sign K q a.2 k else 0
/-- Signed diagonal operator on a specified question. -/
def signed (q : Q) (k : V) := diag J (coeff K q k)
/-- Projector onto the selected question. -/
def branch (q : Q) := coarse J Prod.fst q

/-- Difference between the two signed actions on the selected question. -/
def cost (q : Q) (k : V) :=
  walk K X q k *ᵥ branch J q *ᵥ v - signed K J q k *ᵥ v

omit [DecidableEq V] in
/-- The signed component has the norm of the question projection. -/
lemma signed_sq (q : Q) (k : V) : N₂ (signed K J q k *ᵥ v) = N₂ (branch J q *ᵥ v) := by
  rw [signed,diag_sq,branch,part_sq]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : a.1 = q <;> simp [coeff,h,sign_sq]

omit [DecidableEq V] in
/-- Compute the total cost outside the reference question. -/
lemma outside (k : V) :
    ∑ q, (if q = z.1 then 0 else N₂ (cost K J X v q k)) ≤
      4*other (group J Prod.fst) v z.1 := by
  rw [other,mul_sum]
  refine sum_le_sum fun q _ => ?_
  by_cases h : q = z.1
  · simp [h]
  simp only [if_neg h,cost]
  refine (double _ _).trans ?_
  rw [walk,sq_unit (obs_unit _ _),signed_sq]
  change 2*_ + 2*_ ≤ 4*N₂ (branch J q *ᵥ v)
  linarith

omit [DecidableEq V] in
/-- The signed question components preserve total squared norm. -/
lemma signed_total (k : V) : ∑ q, N₂ (signed K J q k *ᵥ v) = N₂ v := by
  simp only [signed_sq]
  exact total (group J Prod.fst) v

end

/-! Joint accounting for the wrong question and the signed deviation (sec:freegame). -/
section

/-- Signed action minus the corresponding reference midpoint action. -/
def deviation (k : V) :=
  (signed K J z.1 k - sign K z.1 z.2 k • center J z) *ᵥ v

omit [Fintype Q] in
/-- Bound the combined wrong-question and sign charge on a single outcome. -/
lemma charge_one (a : Z) :
    4 * (if a.1 = z.1 then (0 : ℝ) else 1) + 4*(U V).E (fun k =>
        (coeff K z.1 k a - sign K z.1 z.2 k * mid z a)^2) ≤
      5*(if a = z then 0 else 1) := by
  by_cases h : a = z
  · subst a
    simp [coeff,mid,Draw.const]
  by_cases hq : a.1 = z.1
  · simp only [coeff,mid,if_pos hq,if_neg h]
    linarith only [sign_mid K z.1 a.2 z.2]
  simp only [coeff,mid,if_neg hq,if_neg h,zero_sub,neg_sq,mul_pow,sign_sq,Draw.const]
  norm_num

/-- Charge both deviations to five times the mass outside the reference outcome. -/
lemma charge :
    4*other (group J Prod.fst) v z.1 +
    4*(U V).E (fun k => N₂ (deviation K J v z k)) ≤ 5*other J v z := by
  simp only [deviation,signed,center,← diag_scale,← diag_sub,diag_sq]
  rw [missed,other,Draw.sum,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  have h := mul_le_mul_of_nonneg_right (charge_one K z a) (sq_nonnegative (J.E a *ᵥ v))
  rw [Draw.scale']
  simpa only [add_mul,mul_assoc,ite_mul,zero_mul,one_mul] using h

end

/-! Separate one disagreeing block, using the full X stack (sec:freegame). -/
section

/-- Group of outcomes matching the reference in one restricted test. -/
def cell (i : Fin 3) := coarse J (K.test i) (K.test i z)
/-- Displacement of the matching group from the midpoint. -/
def leftOver (i : Fin 3) := (cell K J z i - center J z) *ᵥ v

/-- Difference of the observed and reference signs. -/
def delta (k u : V) := sign K z.1 u k - sign K z.1 z.2 k

/-- The selected block in the correct question component of the X stack. -/
def piece (k u : V) := delta K z k u •
  (X.E u *ᵥ cell K J z (pick K z u) *ᵥ v)

/-- Error remaining after removing the selected block. -/
def residue (k u : V) := X.E u *ᵥ cost K J X v z.1 k - piece K J X v z k u

omit [Fintype ι] [DecidableEq ι] in
/-- Insert the common midpoint into the scalar-vector difference. -/
lemma rearrange (a b : ℝ) (w x y t : ι → ℂ) :
    a • w - x - (a-b) • t =
    a • (w-y) - (x-b • y) - (a-b) • (t-y) := by
  simp only [sub_smul,smul_sub]
  abel

/-- Decompose the residual error into the midpoint deviations. -/
lemma rearranged (k u : V) :
    residue K J X v z k u =
    sign K z.1 u k • (X.E u *ᵥ (branch J z.1 - center J z) *ᵥ v) -
    X.E u *ᵥ deviation K J v z k -
    delta K z k u • (X.E u *ᵥ leftOver K J v z (pick K z u)) := by
  unfold residue cost piece delta deviation leftOver
  rw [mulVec_sub,mulVec_mulVec _ _ (walk K X z.1 k)]
  simp only [walk,proj_obs,smul_mulVec,sign,Matrix.sub_mulVec,mulVec_sub,mulVec_smul]
  exact rearrange _ _ _ _ _ _

/-- Bound the squared residual by the separate squared deviations. -/
lemma residue_bound (k u : V) :
    N₂ (residue K J X v z k u) ≤
    4*N₂ (X.E u *ᵥ (branch J z.1 - center J z) *ᵥ v) +
    4*N₂ (X.E u *ᵥ deviation K J v z k) +
    2*((delta K z k u)^2 * N₂ (X.E u *ᵥ leftOver K J v z (pick K z u))) := by
  rw [rearranged]
  refine (triple _ _ _).trans ?_
  rw [sq_scale,sq_scale,sign_sq,one_mul]

end

/-! costshift.tex specialized to the three active blocks of costpacked.tex, sec:packed. -/

/-- Pay for the selected displacement by summing the three midpoint costs. -/
lemma selected :
    ∑ u, N₂ (X.E u *ᵥ leftOver K J v z (pick K z u)) ≤ 3 * (other J v z / 4) := by
  calc
    _ ≤ ∑ u, ∑ i, N₂ (X.E u *ᵥ leftOver K J v z i) := by
      exact sum_le_sum fun u _ => single_le_sum (f:=fun i =>
        N₂ (X.E u *ᵥ leftOver K J v z i)) (fun _ _ => sq_nonnegative _) (mem_univ _)
    _ = _ := by
      rw [sum_comm]
      simp only [total,leftOver,cell,midway,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      norm_num

/-- Average each signed residual with the parity bound. -/
lemma integrated (u : V) :
    (U V).E (fun k => N₂ (residue K J X v z k u)) ≤
    4*N₂ (X.E u *ᵥ (branch J z.1 - center J z) *ᵥ v) +
    4*(U V).E (fun k => N₂ (X.E u *ᵥ deviation K J v z k)) +
    4*N₂ (X.E u *ᵥ leftOver K J v z (pick K z u)) := by
  refine ((U V).mono (fun k => residue_bound K J X v z k u)).trans ?_
  rw [Draw.add,Draw.add,Draw.const,Draw.scale,Draw.scale,Draw.scale']
  apply add_le_add le_rfl
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (show 2*(U V).E (fun k => (delta K z k u)^2) ≤ 4 by
    unfold delta
    linarith only [sign_diff K z.1 u z.2]) (sq_nonnegative _)

/-- Bound the combined charge after using all three block comparisons. -/
lemma three :
    4*other (group J Prod.fst) v z.1 +
    (U V).E (fun k => ∑ u, N₂ (residue K J X v z k u)) ≤
    9*other J v z := by
  have h := sum_le_sum (s:=univ) (fun u _ => integrated K J X v z u)
  simp only [sum_add_distrib,← mul_sum,← Draw.sum,total,branch,midway] at h
  linarith only [h,charge K J v z,selected K J X v z]

/-! Drop the selected-block condition after character averaging (sec:freegame). -/

/-- Sum the projected masses of all failing block tests. -/
def aux :=
  ∑ i, ∑ u, if K.bad i u (K.test i z) then N₂ (X.E u *ᵥ cell K J z i *ᵥ v) else 0

/-- The total auxiliary failure mass is nonnegative. -/
lemma aux_nn : 0 ≤ aux K J X v z := by
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split; exact sq_nonnegative _; exact le_rfl

/-- Remove the choice of a particular failing block after averaging signs. -/
lemma enlarge :
    (U V).E (fun k => ∑ u, N₂ (piece K J X v z k u)) ≤ 2*aux K J X v z := by
  rw [Draw.sum,aux,sum_comm (f:=fun i u =>
    if K.bad i u (K.test i z) then N₂ (X.E u *ᵥ cell K J z i *ᵥ v) else 0),mul_sum]
  refine sum_le_sum fun u _ => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (single_le_sum (f:=fun i =>
    if K.bad i u (K.test i z) then N₂ (X.E u *ᵥ cell K J z i *ᵥ v) else 0)
    (fun _ _ => by dsimp only; split; exact sq_nonnegative _; exact le_rfl) (mem_univ (pick K z u)))
    (by norm_num : (0 : ℝ) ≤ 2))
  by_cases h : K.bad (pick K z u) u (K.test (pick K z u) z)
  · simp only [piece,sq_scale,Draw.scale',if_pos h]
    exact mul_le_mul_of_nonneg_right (sign_diff K z.1 u z.2) (sq_nonnegative _)
  simp only [piece,delta,picked K z u h,sub_self,zero_smul,zero,Draw.const,if_neg h,mul_zero]
  exact le_rfl

end MIPStar.GapFormal.ScalePrice.Travel
