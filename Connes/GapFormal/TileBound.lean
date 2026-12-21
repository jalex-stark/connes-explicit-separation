import Connes.GapFormal.TileLower

/-! costfree.tex eq:fourier. All seven comparisons on the same vector. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Tile
open Signal (Draw)
open Incidence Incidence.Design
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

variable {F V A B : Type} [Field F] [Fintype F] [CharP F 2]
    [AddCommGroup V] [Module F V] [Fintype V]
local notation "U" => Draw.uniform

section
variable (D : Design F V) (P : Pairing F V)
variable (L : A → V × V) (R : B → V × V)
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype A] [Fintype B] (S : Board Label A B ι κ) (v : ι × κ → ℂ)
open BridgeJoin (event event_nn event_le)
open Real

/-- Weighted sum of seven root disagreement costs. -/
def payment (x y : ℝ) :=
  bill 0
    ((x : ℝ) * sqrt (e12 L R S v))
    ((y : ℝ) * sqrt (e32 D P L R S v))
    ((y : ℝ) * sqrt (e31 D P L R S v))
    ((y : ℝ) * sqrt (e33 D P L R S v))
    ((x : ℝ) * sqrt (e13 L R S v))
    ((x : ℝ) * sqrt (e23 L R S v))
    ((x : ℝ) * sqrt (e21 L R S v))

/-- Apply the full square path estimate with both mask corrections. -/
theorem seven :
    sqrt retained * sqrt (S.cubeMean (grid P L R) P.twist v unif) ≤
      payment D P L R S v (sqrt p₁) (sqrt p₃) := by
  have h (z : Tape F V) := S.path (t D z) (mask D P L R z) v v
  refine (restore D P L R S v).trans ?_
  refine (rms_mono law.pos (fun _ => chord_nn _ _) h).trans ?_
  refine (rms_bill law.pos _ _ _ _ _ _ _ _).trans ?_
  refine bill_mono ?_ (step12 D P L R S v)
    (step32 D P L R S v)
    (step31 D P L R S v)
    (step33 D P L R S v)
    (step13 D P L R S v)
    (step23 D P L R S v)
    (step21 D P L R S v)
  rw [rms_const law.total _ (chord_nn v v)]
  simp [chord,BridgeJoin.sq]

/-! costpacked.tex. Rational upper prices with room inside the loss divisor (sec:packed). -/

/-- Bound the square root of the first price by the retained mass term. -/
private lemma first_price : sqrt p₁ ≤ sqrt retained * (2935/1000) := by
  apply (sqrt_le_left (by positivity : 0 ≤ sqrt retained * (2935/1000))).mpr
  rw [mul_pow,sq_sqrt (by norm_num [retained] : 0 ≤ retained)]
  norm_num [retained,p₁,price]

/-- Bound the square root of the third price by the retained mass term. -/
private lemma third_price : sqrt p₃ ≤ sqrt retained * (2950/1000) := by
  apply (sqrt_le_left (by positivity : 0 ≤ sqrt retained * (2950/1000))).mpr
  rw [mul_pow,sq_sqrt (by norm_num [retained] : 0 ≤ retained)]
  norm_num [retained,p₃,price,factor]

/-- Rational prices for the ordinary cells and the bottom row. -/
def budget := payment D P L R S v (2935/1000) (2950/1000)

/-- Bound the cost of independent uniform masks by the rational price. -/
theorem uniform :
    sqrt (S.cubeMean (grid P L R) P.twist v unif) ≤ budget D P L R S v := by
  apply le_of_mul_le_mul_left _ (sqrt_pos.mpr (by norm_num [retained] : 0 < retained))
  refine (seven D P L R S v).trans ?_
  unfold budget payment bill
  linarith only [
    mul_le_mul_of_nonneg_right first_price (sqrt_nonneg (e12 L R S v)),
    mul_le_mul_of_nonneg_right third_price (sqrt_nonneg (e32 D P L R S v)),
    mul_le_mul_of_nonneg_right third_price (sqrt_nonneg (e31 D P L R S v)),
    mul_le_mul_of_nonneg_right third_price (sqrt_nonneg (e33 D P L R S v)),
    mul_le_mul_of_nonneg_right first_price (sqrt_nonneg (e13 L R S v)),
    mul_le_mul_of_nonneg_right first_price (sqrt_nonneg (e23 L R S v)),
    mul_le_mul_of_nonneg_right first_price (sqrt_nonneg (e21 L R S v))]

end

/-! costfree.tex, eq:fourier. Vector-valued Parseval for a symmetric pairing. -/
open BridgeWalsh (ip ip_self ip_sym ip_sum_r ip_smul_l ip_smul_r)
open BridgeHybrid (group part)
local notation "N₂" => BridgeJoin.sq

section
variable (P : Pairing F V) {ι : Type} [Fintype ι]

/-- Expand the squared norm of a vector sum into real inner products. -/
lemma square {I : Type} [Fintype I] (f : I → ι → ℂ) :
    N₂ (∑ i, f i) = ∑ i, ∑ j, ip (f i) (f j) := by
  rw [← ip_self,ip_sum_r]
  refine sum_congr rfl fun i _ => ?_
  rw [ip_sym,ip_sum_r]

/-- Walsh transform of a vector array for the fixed binary pairing. -/
def walsh (f : V → ι → ℂ) (u : V) :=
  ∑ i, sgn (P.twist.bit i u) • f i

omit [Fintype F] in
/-- Uniform mean square of the transform equals the original counting norm. -/
lemma parseval (f : V → ι → ℂ) :
    (U V).E (fun x => N₂ (walsh P f x)) = ∑ i, N₂ (f i) := by
  simp only [walsh,square,ip_smul_l,ip_smul_r,← mul_assoc,Draw.sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [Draw.scale']
  have h (j : V) :
      (U V).E (fun x => sgn (P.twist.bit j x)*sgn (P.twist.bit i x)) =
        if j = i then 1 else 0 :=
    walsh_rows P.twist P.injective j i
  simp only [h,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,ip_self]

omit [Fintype F] [Fintype ι] in
/-- The Walsh transform respects subtraction. -/
lemma walsh_sub (f g : V → ι → ℂ) (u : V) :
    walsh P (fun i => f i - g i) u = walsh P f u - walsh P g u := by
  simp only [walsh,smul_sub,sum_sub_distrib]

end

/-! costfree.tex. The measured seed projectors and their Walsh transforms (sec:freegame). -/
section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype A] [Fintype B] [DecidableEq V]
variable (P : Pairing F V)

section

omit [Fintype F]

omit [DecidableEq V] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- Distribute a left finite sum over a tensor product. -/
lemma kron_left {I : Type} [Fintype I] (f : I → Op ι) (x : Op κ) :
    (∑ i, f i) ⊗ₖ x = ∑ i, f i ⊗ₖ x := by
  ext
  simp only [Matrix.sum_apply,kroneckerMap_apply,Finset.sum_mul]

omit [DecidableEq V] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- Distribute a right finite sum over a tensor product. -/
lemma kron_right {I : Type} [Fintype I] (x : Op ι) (f : I → Op κ) :
    x ⊗ₖ (∑ i, f i) = ∑ i, x ⊗ₖ f i := by
  ext
  simp only [Matrix.sum_apply,kroneckerMap_apply,Finset.mul_sum]

/-- Signed observable obtained by applying a parity to the measured answer. -/
def phaseOp (M : Projectors A ι) (f : A → V) (x : V) :=
  obs M (fun a => P.twist.bit (f a) x)

/-- Regroup the observable by its vector readout. -/
lemma grouped (M : Projectors A ι) (f : A → V) (x : V) :
    phaseOp P M f x = ∑ i, sgn (P.twist.bit i x) • (group M f).E i := by
  simp only [phaseOp,obs,group,BridgeHybrid.part,Finset.smul_sum,smul_ite,smul_zero]
  rw [sum_comm (s:=univ (α:=V))]
  simp only [sum_ite_eq,mem_univ,ite_true]

variable (v : ι × κ → ℂ)

/-- Identify left action with the Walsh transform of the projected vectors. -/
lemma on_left (M : Projectors A ι) (f : A → V) (x : V) :
    (phaseOp P M f x ⊗ₖ (1 : Op κ)) *ᵥ v =
      walsh P (fun i => ((group M f).E i ⊗ₖ (1 : Op κ)) *ᵥ v) x := by
  simp only [walsh,grouped,kron_left,smul_kronecker,sum_mulVec,Matrix.smul_mulVec]

/-- Identify right action with the Walsh transform of the projected vectors. -/
lemma on_right (M : Projectors B κ) (f : B → V) (x : V) :
    ((1 : Op ι) ⊗ₖ phaseOp P M f x) *ᵥ v =
      walsh P (fun i => ((1 : Op ι) ⊗ₖ (group M f).E i) *ᵥ v) x := by
  simp only [walsh,grouped,kron_right,kronecker_smul,sum_mulVec,Matrix.smul_mulVec]

end

/-! Translating a Walsh sum on any finite register (sec:freegame). -/

omit [Fintype F] [DecidableEq V]

include F in
omit [Fintype V] in
/-- Each vector is its own additive inverse in the binary space. -/
lemma involution (w : V) : w+w = 0 := by
  calc
    _ = ((1:F)+1) • w := by rw [add_smul,one_smul]
    _ = _ := by rw [CharTwo.add_self_eq_zero,zero_smul]

include F in
omit [Fintype V] in
/-- Adding the same vector twice fixes the initial value. -/
lemma add_twice (w x : V) : x+w+w = x := by
  rw [add_assoc,involution (F:=F),add_zero]

omit [Fintype ι] [DecidableEq ι] in
/-- Translating the input multiplies the Walsh coefficient by the corresponding sign. -/
lemma translation (w x : V) (f : V → ι → ℂ) :
    walsh P (fun j => f (j+w)) x = sgn (P.twist.bit x w) • walsh P f x := by
  unfold walsh
  conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight w)]
  simp only [Equiv.coe_addRight,add_twice (F:=F),P.addL,sgn_xor,P.symmetric w x,
    Finset.smul_sum,smul_smul]
  exact sum_congr rfl fun i _ => by rw [mul_comm]

omit [DecidableEq ι] in
/-- Move a common matrix action outside the Walsh sum. -/
lemma applied (f : V → ι → ℂ) (x : V) (T : Op ι) :
    walsh P (fun j => T *ᵥ f j) x = T *ᵥ walsh P f x := by
  simp only [walsh,mulVec_sum,mulVec_smul]

end

/-! Eq:fourier as a genuine array of projections (sec:freegame). -/
variable (L : A → V × V) (R : B → V × V)
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype A] [Fintype B] (S : Board Label A B ι κ) (v : ι × κ → ℂ)
open BridgeJoin (event event_nn event_le)

variable (P : Pairing F V) [DecidableEq V]

section

omit [Fintype F]

/-- First row projectors grouped by the seed value. -/
def seedL := group S.row1 (fun a => (L a).1)
/-- First column projectors grouped by the seed value. -/
def seedR := group S.col1 (fun b => (R b).1)
/-- Joint vector after a left seed projection. -/
def basisL (j : V) := ((seedL L S).E j ⊗ₖ (1 : Op κ)) *ᵥ v
/-- Joint vector after a right seed projection. -/
def basisR (j : V) := ((1 : Op ι) ⊗ₖ (seedR R S).E j) *ᵥ v

/-- Signed observable from the second row. -/
def X (k : V) := phaseOp P S.row2 (fun a => (L a).2) k
/-- Signed observable from the second column. -/
def Y (k : V) := phaseOp P S.col2 (fun b => (R b).2) k

/-- Difference between the left branch and the translated signed right branch. -/
def difference (k j : V) :=
  basisL L S v j - (X L S P k ⊗ₖ Y R S P k) *ᵥ basisR R S v (j+k)

/-- Compute the Walsh transform of the translated difference. -/
lemma transformed (k x : V) : walsh P (difference L R S v P k) x =
    (phaseOp P S.row1 (fun a => (L a).1) x ⊗ₖ (1 : Op κ)) *ᵥ v -
    (X L S P k ⊗ₖ Y R S P k) *ᵥ
      (sgn (P.twist.bit x k) •
        (((1 : Op ι) ⊗ₖ phaseOp P S.col1 (fun b => (R b).1) x) *ᵥ v)) := by
  unfold difference
  rw [walsh_sub,applied,translation P k x (basisR R S v),on_left,on_right]
  rfl

/-- Identify the endpoint cost with a transformed squared norm. -/
lemma array (k x : V) :
    cost P S v (grid P L R) x k = N₂ (walsh P (difference L R S v P k) x) := by
  have h := kron_unit (show (1 : Op ι)ᴴ * 1 = 1 by simp)
    (obs_unit S.col2 (fun b => P.twist.bit (R b).2 k))
  rw [cost,Board.endpoint,← chord_unit h,chord_sq,transformed]
  simp only [Board.start,Board.finish,Grid.cube,Grid.mask,grid,code,BridgePath.joint,
    X,Y,phaseOp,← Matrix.smul_mulVec,← kronecker_smul,mulVec_mulVec,
    ← mul_kronecker_mul,obs_square,Matrix.one_mul,Matrix.mul_one]

end

/-! The exact branch vectors with counting measure on r. -/

/-- Branch vector indexed by both seed outcomes. -/
def branch (j r : V) :=
  (X L S P (j+r) ⊗ₖ Y R S P (j+r)) *ᵥ basisR R S v r

omit [Fintype F] in
/-- Use Parseval to recover the sum over individual translated differences. -/
lemma restore_array :
    S.cubeMean (grid P L R) P.twist v unif =
      (U V).E (fun k => ∑ j, N₂ (difference L R S v P k j)) := by
  change (U V).E (fun k => (U V).E (fun x => cost P S v (grid P L R) x k)) = _
  refine Draw.cong _ fun k => ?_
  simp only [array,parseval]

omit [Fintype F] in
/-- Relabel by the right seed while retaining counting measure on the branches. -/
lemma relabel :
    S.cubeMean (grid P L R) P.twist v unif =
      (U V).E (fun j => ∑ r, N₂ (basisL L S v j - branch L R S v P j r)) := by
  rw [restore_array,Draw.sum,Draw.sum]
  simp only [Draw.E,Draw.uniform,← mul_sum]
  rw [sum_comm (f:=fun r j => N₂ (basisL L S v j - branch L R S v P j r))]
  apply congrArg ((Fintype.card V:ℝ)⁻¹ * ·)
  refine sum_congr rfl fun j _ => ?_
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addLeft j)]
  have h (k : V) : j+(j+k) = k := by rw [← add_assoc,involution (F:=F),zero_add]
  simp only [difference,branch,Equiv.coe_addLeft,h]

variable (D : Design F V)

/-- Shift comparison for the two merged measurements and their translation parities. -/
theorem fourier :
    Real.sqrt ((U V).E (fun j => ∑ r, N₂ (basisL L S v j - branch L R S v P j r))) ≤
      budget D P L R S v := by
  rw [← relabel]
  exact uniform D P L R S v

end MIPStar.GapFormal.ScalePrice.Tile
