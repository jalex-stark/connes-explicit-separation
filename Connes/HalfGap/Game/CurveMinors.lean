import Connes.HalfGap.Base
import Connes.HalfGap.Game.Condition
import Connes.HalfGap.Game.CurveCount
import Connes.HalfGap.Game.Local
import Connes.HalfGap.Game.MenuCost
import Connes.HalfGap.Lemmas.CutoffPenalty
import Connes.HalfGap.Lemmas.Samples

/-! The shifted Hankel construction with thirteen factors in dimension seventeen. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Codes
open Wire Curve Finset Module
open ScalePrice.Wire (evalAt root_set)
open ScalePrice.SumTest (Degree)
open ScalePrice.Codes (Highest)
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]

section

namespace Adjacent

/-- Allowed exponent vector for an seventeen-variable label (eq:capacity). -/
abbrev Exponent := Words 17 13

/-- Reverse the order of the thirteen layer indices at odd positions (eq:capacity). -/
def rank (i : Fin 17) (k : Fin 13) : ℕ :=
  if i.val % 2 = 0 then k.val else 12-k.val

/-- Positions using the selected factor in the decomposition of an exponent (eq:capacity). -/
def layer (a : Exponent) (k : Fin 13) := univ.filter fun i => rank i k < (a.val i).val

/-- No two consecutive indices occur in the selected set (eq:capacity). -/
def Sparse (S : Finset (Fin 17)) := ∀ i ∈ S, ∀ j ∈ S, i.val+1 ≠ j.val

/-- Alternating from opposite ends prevents adjacent entries in a layer (eq:capacity). -/
lemma sparse (a : Exponent) (k) : Sparse (layer a k) := by
  intro i hi j hj h
  have e := a.property.2 i j h
  have x := (mem_filter.mp hi).2
  have y := (mem_filter.mp hj).2
  unfold rank at x y
  split at x <;> split at y <;> omega

/-- Each coordinate appears in exactly as many layers as its exponent (eq:capacity). -/
lemma amount (a : Exponent) (i) : #{k : Fin 13 | i ∈ layer a k} = (a.val i).val := by
  conv_rhs => rw [← card_range (a.val i).val]
  apply card_bij (fun k _ => rank i k)
  · intro k h
    exact mem_range.mpr (mem_filter.mp (mem_filter.mp h).2).2
  · intro k _ l _ e
    unfold rank at e
    split at e <;> omega
  · intro j hj
    have h := mem_range.mp hj
    let k : Fin 13 := ⟨if i.val%2 = 0 then j else 12-j,by split <;> omega⟩
    have e : rank i k = j := by unfold rank k; split <;> simp_all; omega
    exact ⟨k,mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,e ▸ h⟩⟩,e⟩

/-- Group the layer products to recover the original monomial (eq:capacity). -/
theorem product (a : Exponent) (x : Point F) :
    (∏ k, ∏ i ∈ layer a k, x i) = ∏ i, x i^(a.val i).val := by
  have e (k) : (∏ i ∈ layer a k, x i) = ∏ i, if i ∈ layer a k then x i else 1 := by
    rw [← prod_filter,filter_mem_eq_inter,univ_inter]
  simp_rw [e]
  rw [prod_comm]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_filter,prod_const,amount]

/-- Regroup the squared-index weights by coordinate (eq:capacity). -/
theorem weight (a : Exponent) :
    (∑ k, ∑ i ∈ layer a k, i.val^2) = ∑ i, (a.val i).val*i.val^2 := by
  have e (k) : (∑ i ∈ layer a k, i.val^2) = ∑ i, if i ∈ layer a k then i.val^2 else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  simp_rw [e]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter,sum_const,smul_eq_mul,amount]
end Adjacent
end

section
open Adjacent

namespace Block
variable {n : ℕ} (l : Fin n ↪o Fin 17)

/-- Neighboring values cannot both occur in the index list (sec:directions). -/
def Separated := ∀ i j, (l i).val+1 ≠ (l j).val

/-- The increasing enumeration of a sparse set is separated (sec:directions). -/
theorem of_sparse {S : Finset (Fin 17)} (h : Sparse S) :
    Separated (S.orderEmbOfFin rfl) := fun i j =>
  h _ (S.orderEmbOfFin_mem _ i) _ (S.orderEmbOfFin_mem _ j)

/-- The j-th selected index is at least j (sec:directions). -/
lemma base (j : Fin n) : j.val ≤ (l j).val := by
  cases n with
  | zero => exact j.elim0
  | succ n =>
    induction j using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have e := l.strictMono (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
      simp only [Fin.val_castSucc,Fin.val_succ] at *
      omega

/-- Column offset obtained by subtracting the column position from its selected index
(sec:directions). -/
def shift (j : Fin n) := (l j).val-j.val

/-- Nonadjacency makes the column offsets strictly increasing (sec:directions). -/
lemma increasing (h : Separated l) : StrictMono (shift l) := by
  cases n with
  | zero => exact fun i => i.elim0
  | succ n =>
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    have a := base l i.castSucc
    have e := l.strictMono (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
    have k := h i.castSucc i.succ
    unfold shift
    simp only [Fin.val_succ,Fin.val_castSucc] at *
    omega

/-- On the diagonal the shifted index is the original selected coordinate (sec:directions). -/
lemma diag (i : Fin n) : i.val + shift l i = (l i).val :=
  Nat.add_sub_of_le (base l i)
variable (h : Separated l)
include h

/-- Every shifted row and column index lies below seventeen (sec:directions). -/
lemma index_lt (i j : Fin n) : i.val+shift l j < 17 := by
  rcases le_total i j with t|t
  · exact lt_of_le_of_lt (Nat.add_le_add_right (Fin.le_def.mp t) _)
      ((diag l j).trans_lt (l j).isLt)
  · exact lt_of_le_of_lt (Nat.add_le_add_left ((increasing l h).monotone t) _)
      ((diag l i).trans_lt (l i).isLt)

/-- Point coordinate used at one entry of the shifted Hankel matrix (sec:directions). -/
def index (i j : Fin n) : Fin 17 := ⟨_,index_lt l h i j⟩

/-- The diagonal index is the selected coordinate (sec:directions). -/
lemma diagonal (i : Fin n) : index l h i i = l i := Fin.ext (diag l i)

/-- Shifted Hankel submatrix of the point coordinates (sec:directions). -/
def minor (x : Point F) : Matrix (Fin n) (Fin n) F := Matrix.of fun i j => x (index l h i j)
end Block
end

section
open Adjacent

namespace Block
variable {n : ℕ} (l : Fin n ↪o Fin 17)
variable (h : Separated l)

include h in
/-- Strict rearrangement lowers the weighted sum for every nonidentity permutation
(sec:directions). -/
lemma crossing (σ : Equiv.Perm (Fin n)) (e : σ ≠ 1) :
    ∑ i, (σ i).val * shift l i < ∑ i, i.val * shift l i := by
  have v : Monotone (fun i : Fin n => i.val) := fun _ _ t => t
  apply ((v.monovary (increasing l h).monotone).sum_comp_perm_mul_lt_sum_mul_iff
    (σ:=σ)).mpr
  intro m
  have q : StrictMono σ := by
    intro i j t
    exact lt_of_le_of_ne (Fin.le_def.mpr (m (increasing l h t))) (σ.injective.ne t.ne)
  apply e
  ext i
  exact congrArg Fin.val (le_antisymm (q.le_id i) (q.id_le i))

/-- Sum of squared entry indices in one determinant term (sec:directions). -/
def score (σ : Equiv.Perm (Fin n)) := ∑ i, (index l h (σ i) i).val^2

/-- Expand the permutation weight to isolate the rearrangement term (sec:directions). -/
lemma score_eq (σ : Equiv.Perm (Fin n)) : score l h σ =
    ((∑ i : Fin n, i.val^2)+2*(∑ i, (σ i).val * shift l i))+(∑ i, (shift l i)^2) := by
  simp only [score,index,add_sq,mul_assoc,sum_add_distrib,← Finset.mul_sum]
  rw [Equiv.sum_comp σ (fun i => i.val^2)]

/-- The diagonal term uniquely maximizes the squared-index weight (sec:directions). -/
theorem unique (σ : Equiv.Perm (Fin n)) (e : σ ≠ 1) :
    score l h σ < ∑ i, (l i).val^2 := by
  have t : (∑ i, (l i).val^2) = score l h 1 := by
    simp only [score,Equiv.Perm.one_apply,diagonal]
  rw [t,score_eq,score_eq]
  simp only [Equiv.Perm.one_apply]
  exact Nat.add_lt_add_right (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left
    (crossing l h σ e) (by decide)) _) _
end Block
end

section

/-- Scale coordinate i by t to the power i squared (sec:directions). -/
def dilate (x : Point F) (t : F) : Point F := fun i => x i*t^(i.val^2)
open Adjacent

namespace Block
variable {n : ℕ} (l : Fin n ↪o Fin 17) (h : Separated l) (x : Point F)

/-- Each shifted minor is affine along every curve direction (sec:directions). -/
lemma degree (s : F) : Degree 1 (fun t => (minor l h (x+t • direction s)).det) := by
  have e (t : F) :
      minor l h (x+t • direction s) = minor l h x +
        t • Matrix.vecMulVec (fun i : Fin n => s^i.val) (fun j => s^(shift l j)) := by
    ext i j
    simp only [minor,Matrix.of_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      direction,index,pow_add,Matrix.add_apply,Matrix.smul_apply,Matrix.vecMulVec_apply]
  simp only [e]
  exact ScalePrice.Codes.Block.rank_one ..
open Equiv

/-- Signed summand of the determinant expansion for one permutation (sec:directions). -/
def contribution (σ : Perm (Fin n)) :=
  ((Perm.sign σ : ℤ) : F)*∏ i, minor l h x (σ i) i

/-- Track a permutation term under the weighted dilation (sec:directions). -/
theorem price (σ : Perm (Fin n)) :
    Highest (score l h σ) (contribution l h x σ)
      (fun t => contribution l h (dilate x t) σ) := by
  exact ScalePrice.Codes.Highest.scale _ (ScalePrice.Codes.Highest.prod (I:=Fin n) (w:=fun i =>
    (index l h (σ i) i).val^2)
    (a:=fun i => x (index l h (σ i) i)) (f:=fun i t => dilate x t (index l h (σ i) i))
    univ fun i => ScalePrice.Codes.Highest.term _ _)

/-- At the diagonal weight only the identity permutation contributes (sec:directions). -/
theorem piece (σ : Perm (Fin n)) :
    Highest (∑ i, (l i).val^2) (if σ = 1 then ∏ i, x (l i) else 0)
      (fun t => contribution l h (dilate x t) σ) := by
  split
  next e =>
    subst σ
    simpa only [contribution,score,Perm.one_apply,minor,Matrix.of_apply,diagonal,map_one,
      Units.val_one,Int.cast_one,one_mul] using price l h x 1
  next e => exact (price l h x σ).raise (unique l h σ e)

/-- The highest weighted coefficient of the minor is the product of its selected coordinates
(sec:directions). -/
theorem highest :
    Highest (∑ i, (l i).val^2) (∏ i, x (l i))
      (fun t => (minor l h (dilate x t)).det) := by
  have m := ScalePrice.Codes.Highest.sum (a:=fun σ => if σ = 1 then ∏ i, x (l i) else (0:F))
    (f:=fun σ t => contribution l h (dilate x t) σ) (piece l h x)
  simp only [sum_ite_eq',mem_univ,if_true] at m
  simp only [Matrix.det_apply']
  exact m
end Block
end

section
open Adjacent Polynomial
variable (a : Exponent) (x : Point F)

/-- Determinant on the sparse positions in one layer (eq:capacity). -/
def factor (k : Fin 13) (x : Point F) :=
  (Block.minor _ (Block.of_sparse (sparse a k)) x).det

/-- Product of thirteen shifted Hankel determinants (eq:capacity). -/
def label (x : Point F) := ∏ k, factor a k x

/-- Weighted degree of the target exponent vector (eq:capacity). -/
def order (a : Exponent) := ∑ i, (a.val i).val*i.val^2

/-- Monomial with the prescribed coordinate multiplicities (eq:capacity). -/
def mono (a : Exponent) (x : Point F) := ∏ i, x i^(a.val i).val

/-- The highest coefficient of one determinant uses exactly its layer's coordinates
(eq:capacity). -/
lemma factor_high (k) : Highest (∑ i ∈ Adjacent.layer a k, i.val^2) (∏ i ∈ Adjacent.layer a k, x i)
    (fun t => factor a k (dilate x t)) := by
  let l := (Adjacent.layer a k).orderEmbOfFin rfl
  have e : (∑ j, (l j).val^2) = ∑ i ∈ Adjacent.layer a k, i.val^2 := by
    rw [← sum_image l.injective.injOn (f:=fun i => i.val^2),
      image_orderEmbOfFin_univ]
  have f : (∏ j, x (l j)) = ∏ i ∈ Adjacent.layer a k, x i := by
    rw [← prod_image l.injective.injOn (f:=x),image_orderEmbOfFin_univ]
  rw [← e,← f]
  exact Block.highest _ (Block.of_sparse (sparse a k)) x

/-- The highest weighted coefficient of the product is the target monomial (eq:capacity). -/
theorem leading : Highest (order a) (mono a x) (fun t => label a (dilate x t)) := by
  have m := ScalePrice.Codes.Highest.prod (w:=fun k => ∑ i ∈ Adjacent.layer a k, i.val^2)
    (a:=fun k => ∏ i ∈ Adjacent.layer a k, x i)
    (f:=fun k t => factor a k (dilate x t)) univ (factor_high a x)
  rw [Adjacent.weight,Adjacent.product] at m
  exact m

/-- The product has degree at most thirteen along every allowed direction (eq:capacity). -/
theorem legal : Legal (label a (F:=F)) := by
  intro z s
  have d : ∀ k, Degree 1 (fun t => factor a k (z+t • direction s)) :=
    fun k => Block.degree _ (Block.of_sparse (sparse a k)) z s
  choose p hp r using d
  refine ⟨∏ k, p k,?_,fun t => by simp only [eval_prod,r,label]⟩
  exact (natDegree_prod_le ..).trans ((sum_le_sum (s:=univ) fun k _ => hp k).trans_eq (by simp))

/-- The weighted degree lies strictly below the chosen field size (eq:capacity). -/
lemma order_lt : order a < 2^18 := by
  have e : order a ≤ ∑ _ : Fin 17, 13*16^2 := by
    apply sum_le_sum
    intro i _
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at e
  omega

end
end MIPStar.GapFormal.HalfGap.Codes
end

/-! Full column rank on the fourteen-node grid. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Codes
open Wire Curve Finset Module
open ScalePrice.Wire (evalAt root_set)
open ScalePrice.SumTest (Degree)
open ScalePrice.Codes (Highest)
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]

section
open Polynomial
open scoped Polynomial
open Adjacent
variable (E : Fin 14 ↪ F)

/-- Coefficient functional on one univariate Lagrange basis polynomial (sec:directions). -/
def dual (a b : Fin 14) := (Lagrange.basis univ E b).coeff a.val

/-- The univariate functional selects only the matching power (sec:directions). -/
lemma extract (a c : Fin 14) :
    (∑ b : Fin 14, E b^c.val*dual E a b) = if a = c then 1 else 0 := by
  have h : (X^c.val : F[X]).degree < ↑(#(univ : Finset (Fin 14))) := by
    rw [degree_X_pow,card_univ,Fintype.card_fin]
    exact_mod_cast c.isLt
  have e := congrArg (fun p : F[X] => p.coeff a.val)
    (Lagrange.eq_interpolate E.injective.injOn h)
  simpa only [Lagrange.interpolate_apply,eval_pow,eval_X,finset_sum_coeff,coeff_C_mul,
    coeff_X_pow,dual,Fin.val_inj,eq_comm] using e.symm

/-- Product of coefficient functionals on the interpolation grid (sec:directions). -/
def kernel (a : Exponent) (v : Grid) := ∏ i, dual E (a.val i) (v i)

/-- The product functional separates any two admissible monomials (sec:directions). -/
theorem extract_mono (a b : Exponent) :
    (∑ v, mono b (grid E v)*kernel E a v) = if a = b then 1 else 0 := by
  unfold mono grid kernel
  simp only [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin 17) t => E t^(b.val i).val * dual E (a.val i) t)]
  simp_rw [extract]
  split
  next e => subst b; simp
  next e =>
    obtain ⟨i,h⟩ := Function.ne_iff.mp (Subtype.val_injective.ne e)
    exact prod_eq_zero (mem_univ i) (if_neg h)

include E in
/-- A vanishing linear combination of grid monomials has zero coefficients (sec:directions). -/
theorem unique_mono {c : Exponent → F} (h : ∀ x, ∑ a, c a*mono a x = 0) (b) :
    c b = 0 := by
  have m : (∑ v, (∑ a, c a*mono a (grid E v))*kernel E b v) = 0 := by
    simp only [h,zero_mul,sum_const_zero]
  simp only [Finset.sum_mul,mul_assoc] at m
  rw [sum_comm] at m
  simp only [← Finset.mul_sum,extract_mono] at m
  simpa using m
end

section
open Polynomial
open scoped Polynomial
open Adjacent
variable (E : Fin 14 ↪ F)
variable (c : Exponent → F)

/-- At the chosen maximal weight only terms of exactly that weight can contribute
(sec:directions). -/
lemma weighted (w : ℕ) (h : ∀ a, c a ≠ 0 → order a ≤ w) (x : Point F) (a : Exponent) :
    Highest w ((if order a = w then c a else 0)*mono a x)
      (fun t => c a*label a (dilate x t)) := by
  by_cases e : c a = 0
  · simp only [e,ite_self,zero_mul]
    exact ⟨0,by simp,by simp,fun _ => by simp⟩
  rcases (h a e).eq_or_lt with hw|hw
  · rw [if_pos hw,← hw]
    exact (leading a x).scale _
  · rw [if_neg hw.ne,zero_mul]
    exact ((leading a x).scale (c a)).raise hw
variable [Fintype F] (q : Fintype.card F = 2^18)
include E q

/-- Use the highest weight and dual grid functionals to rule out a nontrivial label relation
(sec:directions). -/
theorem no_relation (h : ∀ x, ∑ a, c a*label a x = 0) (b : Exponent) : c b = 0 := by
  by_contra hb
  let u := univ.filter fun a => c a ≠ 0
  have he : u.Nonempty := ⟨b,mem_filter.mpr ⟨mem_univ b,hb⟩⟩
  obtain ⟨j,hj,max⟩ := exists_max_image u order he
  have mx (a) (ha : c a ≠ 0) : order a ≤ order j := max a (mem_filter.mpr ⟨mem_univ _,ha⟩)
  let d := fun a => if order a = order j then c a else 0
  have r (x : Point F) : ∑ a, d a*mono a x = 0 := by
    have t := ScalePrice.Codes.Highest.sum (a:=fun a => d a*mono a x)
      (f:=fun a t => c a*label a (dilate x t)) (weighted c (order j) mx x)
    exact t.vanish (by rw [q]; exact order_lt j) (fun t => h _)
  have z := unique_mono E r j
  simp only [d,if_true] at z
  exact (mem_filter.mp hj).2 z
end

section
open Polynomial
open scoped Polynomial
open Adjacent
variable (E : Fin 14 ↪ F)
variable [Fintype F]

include E in
/-- Fourteen distinct zeros force a degree-thirteen function to vanish (sec:directions). -/
lemma on_nodes {f : F → F} (h : Degree 13 f) (k : ∀ i, f (E i) = 0) (t) : f t = 0 := by
  obtain ⟨p,hp,r⟩ := h
  by_cases z : p = 0
  · rw [← r,z,eval_zero]
  have e : univ.image E ⊆ univ.filter (fun x => p.eval x = 0) := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_univ _,(r _).trans (k i)⟩
  have y := (card_le_card e).trans (root_set z hp)
  rw [card_image_of_injective _ E.injective,card_univ,Fintype.card_fin] at y
  omega

/-- Successive coordinate interpolation propagates vanishing from the whole grid
(sec:directions). -/
lemma vanishes {f : Point F → F} (h : Individual 13 f) (e : ∀ i, f (grid E i) = 0)
    (x : Point F) : f x = 0 := by
  have t (S : Finset (Fin 17)) (z : Point F) (k : ∀ i, i ∉ S → z i ∈ Set.range E) :
      f z = 0 := by
    induction S using Finset.induction_on generalizing z with
    | empty =>
      choose a ha using fun i => k i (notMem_empty _)
      rw [show z = grid E a from funext fun i => (ha i).symm]
      exact e _
    | @insert i S _ ih =>
      have b (a : Fin 14) : f (Function.update z i (E a)) = 0 := by
        refine ih _ fun j hj => ?_
        by_cases hj' : j = i
        · subst j; rw [Function.update_self]; exact ⟨a,rfl⟩
        rw [Function.update_of_ne hj']
        exact k j (by simp [hj,hj'])
      simpa using on_nodes E (h i z) b (z i)
  exact t univ x (fun i hi => (hi (mem_univ _)).elim)

omit [Fintype F] in
/-- A finite linear combination of legal functions is legal (sec:directions). -/
theorem combine {I : Type} [Fintype I] {u : I → Point F → F}
    (h : ∀ i, Legal (u i)) (a : I → F) :
    Legal (fun x => ∑ i, u i x*a i) := by
  intro x s
  exact Degree.sum (v:=fun i t => u i (x+t • direction s)*a i)
    fun i => (h i x s).mul (Degree.const 0 _)

/-- Matrix of the determinant labels evaluated at the charted grid points (sec:directions). -/
def evaluations (s : Fin 17 ↪ F) : Matrix Grid Exponent F :=
  Matrix.of fun i a => label a (chart s (grid E i))

/-- Restricting the label family to this grid preserves linear independence (sec:directions). -/
theorem free (s : Fin 17 ↪ F) (q : Fintype.card F = 2^18) :
    LinearIndependent F (evaluations E s).col := by
  refine Fintype.linearIndependent_iff.mpr fun c hc => no_relation E c q ?_
  let f : Point F → F := fun x => ∑ a, label a x*c a
  have z (i) : f (chart s (grid E i)) = 0 := by
    have eq := congrFun hc i
    simpa only [f,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm,evaluations,
      Matrix.col,Matrix.of_apply,Pi.zero_apply] using eq
  intro x
  have w := vanishes E (coordinates s (combine legal c)) z ((chart s).symm x)
  simpa only [LinearEquiv.apply_symm_apply,mul_comm] using w
end
end MIPStar.GapFormal.HalfGap.Codes
end

/-! Extend a partial information set and prescribe the values on its rows. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Codes
open Wire Curve Finset Module
open ScalePrice.Wire (evalAt)
open ScalePrice.SumTest (Degree)
open ScalePrice.Codes (Highest)
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F : Type} [Field F]
open Matrix
variable {A B : Type} [Fintype A] [Fintype B]

lemma extend_rows (M : Matrix A B F) (h : LinearIndependent F M.col)
    (s : Set A) (u : LinearIndepOn F M.row s) :
    ∃ t : Set A, s ⊆ t ∧ LinearIndepOn F M.row t ∧ Fintype.card t = Fintype.card B := by
  obtain ⟨t,_,st,g,b⟩ := exists_linearIndepOn_extension u (Set.subset_univ s)
  refine ⟨t,st,b,?_⟩
  rw [Set.image_univ] at g
  have e : Submodule.span F (Set.range (t.restrict M.row)) =
      Submodule.span F (Set.range M.row) := by
    rw [Set.range_restrict]
    exact le_antisymm (Submodule.span_mono (Set.image_subset_range _ _))
      (Submodule.span_le.mpr g)
  have r : M.rank = Fintype.card B := by
    rw [← rank_transpose]
    exact LinearIndependent.rank_matrix (M:=Mᵀ) (by simpa using h)
  rw [← r,rank_eq_finrank_span_row,← e]
  exact (finrank_span_eq_card b).symm

lemma solve_rows (M : Matrix A B F) (t : Set A) (b : LinearIndepOn F M.row t) :
    Function.Surjective (fun c : B → F => fun i : t => (M *ᵥ c) i.val) := by
  let N := M.submatrix (Subtype.val : t → A) id
  have hN : LinearIndependent F N.row := b
  suffices Function.Surjective N.mulVecLin from this
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_fintype_fun_eq_card]
  exact hN.rank_matrix

omit [Fintype B] in
lemma enlarge {D : Type} (M : Matrix A B F) (N : Matrix A D F)
    (f : D → B) (eq : ∀ i j, M i (f j) = N i j)
    (t : Set A) (b : LinearIndepOn F N.row t) : LinearIndepOn F M.row t := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  apply Fintype.linearIndependent_iff.mp b c
  ext j
  have g := congrFun hc (f j)
  simpa only [Set.restrict,Function.comp_apply,Finset.sum_apply,Pi.smul_apply,Matrix.row,eq,
    Pi.zero_apply] using g

end MIPStar.GapFormal.HalfGap.Codes
end
