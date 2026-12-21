import Mathlib.Algebra.Order.Rearrangement
import Mathlib.LinearAlgebra.Matrix.Rank
import Connes.GapFormal.RankOneDegree
import Connes.GapFormal.SourceResult

/-! Dinur/paper/costdirections.tex. Extract top homogeneous parts
by evaluating on x_i t^(i²). Keep a degree bound even when a top
coefficient vanishes at the chosen x (sec:directions). -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Codes
open Wire SumTest Curve Finset Module
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F]

section
open Polynomial
open scoped Polynomial

/-- A polynomial representative of degree at most n with prescribed coefficient at n. -/
def Highest (n : ℕ) (a : F) (f : F → F) : Prop :=
  ∃ p : F[X], p.natDegree ≤ n ∧ p.coeff n = a ∧ ∀ t, p.eval t = f t

namespace Highest
variable {n m : ℕ} {a b : F} {f g : F → F}

/-- Forget the top coefficient and retain the degree bound. -/
lemma degree (h : Highest n a f) : Degree n f := by
  obtain ⟨p,hp,_,he⟩ := h
  exact ⟨p,hp,he⟩

/-- A single degree-n monomial has its stated coefficient at n. -/
lemma term (n : ℕ) (b : F) : Highest n b (fun t => b*t^n) :=
  ⟨C b*X^n,natDegree_C_mul_X_pow_le _ _,by simp,fun t => by simp⟩

/-- A constant is its own coefficient of degree zero. -/
lemma const (a : F) : Highest 0 a (fun _ => a) := ⟨C a,by simp,by simp,fun _ => eval_C⟩

/-- Multiply top coefficients while adding the two degree bounds. -/
lemma mul (h : Highest n a f) (k : Highest m b g) :
    Highest (n+m) (a*b) (fun t => f t*g t) := by
  obtain ⟨p,hp,e,r⟩ := h
  obtain ⟨q,hq,e',s⟩ := k
  exact ⟨p*q,natDegree_mul_le.trans (Nat.add_le_add hp hq),
    by rw [coeff_mul_add_eq_of_natDegree_le hp hq,e,e'],fun t => by rw [eval_mul,r,s]⟩

/-- Scale the tracked coefficient with the function. -/
lemma scale (b : F) (h : Highest n a f) : Highest n (b*a) (fun t => b*f t) := by
  simpa only [zero_add] using (const b).mul h

/-- A strict increase in the degree bound gives a zero coefficient at the new bound. -/
lemma raise (h : Highest n a f) (e : n < m) : Highest m 0 f := by
  obtain ⟨p,hp,_,r⟩ := h
  exact ⟨p,hp.trans e.le,coeff_eq_zero_of_natDegree_lt (hp.trans_lt e),r⟩

/-- Track the product of the designated coefficients through a finite product. -/
lemma prod {I : Type} {w : I → ℕ} {a : I → F} {f : I → F → F}
    (s : Finset I) (h : ∀ i, Highest (w i) (a i) (f i)) :
    Highest (∑ i ∈ s, w i) (∏ i ∈ s, a i) (fun t => ∏ i ∈ s, f i t) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty,prod_empty]; exact const 1
  | @insert i s hi ih =>
    simp only [sum_insert hi,prod_insert hi]
    exact (h i).mul ih

/-- At a common degree bound, the coefficients of a sum add. -/
lemma sum {I : Type} [Fintype I] {a : I → F} {f : I → F → F}
    (h : ∀ i, Highest n (a i) (f i)) :
    Highest n (∑ i, a i) (fun t => ∑ i, f i t) := by
  choose p hp e r using h
  exact ⟨∑ i, p i,natDegree_sum_le_of_forall_le _ _ (fun i _ => hp i),
    by rw [finset_sum_coeff]; simp only [e],fun t => by simp only [eval_finset_sum,r]⟩

/-- Below the field size a vanishing function has zero coefficient at the designated degree. -/
lemma vanish [Fintype F] (h : Highest n a f) (k : n < Fintype.card F)
    (z : ∀ t, f t = 0) : a = 0 := by
  obtain ⟨p,hp,e,r⟩ := h
  by_cases u : p = 0
  · simpa [u] using e.symm
  have l := root_set u hp
  simp only [r,z,filter_true,card_univ] at l
  exact (k.not_ge l).elim

end Highest

end

/-! Strict rearrangement identifies
the unique maximum-weight term even when the field has characteristic two (sec:directions). -/
section
open Adjacent

namespace Block

variable {n : ℕ} (l : Fin n ↪o Fin 18)
variable (h : Separated l)

include h in
/-- Strict rearrangement lowers the weighted sum for every nonidentity permutation. -/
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

/-- Sum of squared entry indices in one determinant term. -/
def score (σ : Equiv.Perm (Fin n)) := ∑ i, (index l h (σ i) i).val^2

/-- Expand the permutation weight to isolate the rearrangement term. -/
lemma score_eq (σ : Equiv.Perm (Fin n)) : score l h σ =
    ((∑ i : Fin n, i.val^2)+2*(∑ i, (σ i).val * shift l i))+(∑ i, (shift l i)^2) := by
  simp only [score,index,add_sq,mul_assoc,sum_add_distrib,← Finset.mul_sum]
  rw [Equiv.sum_comp σ (fun i => i.val^2)]

/-- The diagonal term uniquely maximizes the squared-index weight. -/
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

/-! The determinant realizes one
factor of the product. Track both line degree and the greatest-weight term (sec:directions). -/
section

/-- Scale coordinate i by t to the power i squared. -/
def dilate (x : Point F) (t : F) : Point F := fun i => x i*t^(i.val^2)

open Adjacent
namespace Block
variable {n : ℕ} (l : Fin n ↪o Fin 18) (h : Separated l) (x : Point F)

/-- Each shifted minor is affine along every curve direction. -/
lemma degree (s : F) : Degree 1 (fun t => (minor l h (x+t • direction s)).det) := by
  have e (t : F) :
      minor l h (x+t • direction s) = minor l h x +
        t • Matrix.vecMulVec (fun i : Fin n => s^i.val) (fun j => s^(shift l j)) := by
    ext i j
    simp only [minor,Matrix.of_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      direction,index,pow_add,Matrix.add_apply,Matrix.smul_apply,Matrix.vecMulVec_apply]
  simp only [e]
  exact rank_one ..

open Equiv
/-- Signed summand of the determinant expansion for one permutation. -/
def contribution (σ : Perm (Fin n)) :=
  ((Perm.sign σ : ℤ) : F)*∏ i, minor l h x (σ i) i

/-- Track a permutation term under the weighted dilation. -/
theorem price (σ : Perm (Fin n)) :
    Highest (score l h σ) (contribution l h x σ)
      (fun t => contribution l h (dilate x t) σ) := by
  exact Highest.scale _ (Highest.prod (I:=Fin n) (w:=fun i => (index l h (σ i) i).val^2)
    (a:=fun i => x (index l h (σ i) i)) (f:=fun i t => dilate x t (index l h (σ i) i))
    univ fun i => Highest.term _ _)

/-- At the diagonal weight only the identity permutation contributes. -/
theorem piece (σ : Perm (Fin n)) :
    Highest (∑ i, (l i).val^2) (if σ = 1 then ∏ i, x (l i) else 0)
      (fun t => contribution l h (dilate x t) σ) := by
  split
  next e =>
    subst σ
    simpa only [contribution,score,Perm.one_apply,minor,Matrix.of_apply,diagonal,map_one,
      Units.val_one,Int.cast_one,one_mul] using price l h x 1
  next e => exact (price l h x σ).raise (unique l h σ e)

/-- The highest weighted coefficient of the minor is the product of its selected coordinates. -/
theorem highest :
    Highest (∑ i, (l i).val^2) (∏ i, x (l i))
      (fun t => (minor l h (dilate x t)).det) := by
  have m := Highest.sum (a:=fun σ => if σ = 1 then ∏ i, x (l i) else (0:F))
    (f:=fun σ t => contribution l h (dilate x t) σ) (piece l h x)
  simp only [sum_ite_eq',mem_univ,if_true] at m
  simp only [Matrix.det_apply']
  exact m

end Block

end

/-! Dinur/paper/costdirections.tex eq:capacity. Form each label as
a product of fourteen determinants, with an empty determinant equal
to one. Its greatest-weight part is the prescribed monomial. -/
section
open Adjacent Polynomial

variable (a : Exponent) (x : Point F)

/-- Determinant on the sparse positions in one layer. -/
def factor (k : Fin 14) (x : Point F) :=
  (Block.minor _ (Block.of_sparse (sparse a k)) x).det

/-- Product of fourteen shifted Hankel determinants. -/
def label (x : Point F) := ∏ k, factor a k x

/-- Weighted degree of the target exponent vector. -/
def order (a : Exponent) := ∑ i, (a.val i).val*i.val^2
/-- Monomial with the prescribed coordinate multiplicities. -/
def mono (a : Exponent) (x : Point F) := ∏ i, x i^(a.val i).val

/-- The highest coefficient of one determinant uses exactly its layer's coordinates. -/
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

/-- The highest weighted coefficient of the product is the target monomial. -/
theorem leading : Highest (order a) (mono a x) (fun t => label a (dilate x t)) := by
  have m := Highest.prod (w:=fun k => ∑ i ∈ Adjacent.layer a k, i.val^2)
    (a:=fun k => ∏ i ∈ Adjacent.layer a k, x i)
    (f:=fun k t => factor a k (dilate x t)) univ (factor_high a x)
  rw [Adjacent.weight,Adjacent.product] at m
  exact m

/-- The product has degree at most fourteen along every allowed direction. -/
theorem legal : Legal (label a (F:=F)) := by
  intro z s
  have d : ∀ k, Degree 1 (fun t => factor a k (z+t • direction s)) :=
    fun k => Block.degree _ (Block.of_sparse (sparse a k)) z s
  choose p hp r using d
  refine ⟨∏ k, p k,?_,fun t => by simp only [eval_prod,r,label]⟩
  exact (natDegree_prod_le ..).trans ((sum_le_sum (s:=univ) fun k _ => hp k).trans_eq (by simp))

/-- The weighted degree lies strictly below the chosen field size. -/
lemma order_lt : order a < 2^18 := by
  have e : order a ≤ ∑ _ : Fin 18, 14*17^2 := by
    apply sum_le_sum
    intro i _
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at e
  omega

end

/-! Tensor products of univariate
coefficient functionals separate the monomials in the highest parts.
This auxiliary grid is in the original coordinates (sec:directions). -/
section
open Polynomial
open scoped Polynomial
open Adjacent

variable (E : Fin 15 ↪ F)

section

/-- Coefficient functional on one univariate Lagrange basis polynomial. -/
def dual (a b : Fin 15) := (Lagrange.basis univ E b).coeff a.val

/-- The univariate functional selects only the matching power. -/
lemma extract (a c : Fin 15) :
    (∑ b : Fin 15, E b^c.val*dual E a b) = if a = c then 1 else 0 := by
  have h : (X^c.val : F[X]).degree < ↑(#(univ : Finset (Fin 15))) := by
    rw [degree_X_pow,card_univ,Fintype.card_fin]
    exact_mod_cast c.isLt
  have e := congrArg (fun p : F[X] => p.coeff a.val)
    (Lagrange.eq_interpolate E.injective.injOn h)
  simpa only [Lagrange.interpolate_apply,eval_pow,eval_X,finset_sum_coeff,coeff_C_mul,
    coeff_X_pow,dual,Fin.val_inj,eq_comm] using e.symm

/-- Product of coefficient functionals on the interpolation grid. -/
def kernel (a : Exponent) (v : Grid) := ∏ i, dual E (a.val i) (v i)

/-- The product functional separates any two admissible monomials. -/
theorem extract_mono (a b : Exponent) :
    (∑ v, mono b (grid E v)*kernel E a v) = if a = b then 1 else 0 := by
  unfold mono grid kernel
  simp only [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin 18) t => E t^(b.val i).val * dual E (a.val i) t)]
  simp_rw [extract]
  split
  next e => subst b; simp
  next e =>
    obtain ⟨i,h⟩ := Function.ne_iff.mp (Subtype.val_injective.ne e)
    exact prod_eq_zero (mem_univ i) (if_neg h)

include E in
/-- A vanishing linear combination of grid monomials has zero coefficients. -/
theorem unique_mono {c : Exponent → F} (h : ∀ x, ∑ a, c a*mono a x = 0) (b) :
    c b = 0 := by
  have m : (∑ v, (∑ a, c a*mono a (grid E v))*kernel E b v) = 0 := by
    simp only [h,zero_mul,sum_const_zero]
  simp only [Finset.sum_mul,mul_assoc] at m
  rw [sum_comm] at m
  simp only [← Finset.mul_sum,extract_mono] at m
  simpa using m

end

/-! A relation of highest weight w
gives a relation on just the monomials of weight w. Their coefficient
functionals detect every one separately. -/
section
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
    have t := Highest.sum (a:=fun a => d a*mono a x)
      (f:=fun a t => c a*label a (dilate x t)) (weighted c (order j) mx x)
    exact t.vanish (by rw [q]; exact order_lt j) (fun t => h _)
  have z := unique_mono E r j
  simp only [d,if_true] at z
  exact (mem_filter.mp hj).2 z

end

/-! Restriction to a Cartesian grid
in any direction basis preserves independence of the product labels (sec:directions). -/
variable [Fintype F]

include E in
/-- Fifteen distinct zeros force a degree-fourteen function to vanish. -/
lemma on_nodes {f : F → F} (h : Degree 14 f) (k : ∀ i, f (E i) = 0) (t) : f t = 0 := by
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

/-- Successive coordinate interpolation propagates vanishing from the whole grid. -/
lemma vanishes {f : Point F → F} (h : Individual 14 f) (e : ∀ i, f (grid E i) = 0)
    (x : Point F) : f x = 0 := by
  have t (S : Finset (Fin 18)) (z : Point F) (k : ∀ i, i ∉ S → z i ∈ Set.range E) :
      f z = 0 := by
    induction S using Finset.induction_on generalizing z with
    | empty =>
      choose a ha using fun i => k i (notMem_empty _)
      rw [show z = grid E a from funext fun i => (ha i).symm]
      exact e _
    | @insert i S _ ih =>
      have b (a : Fin 15) : f (Function.update z i (E a)) = 0 := by
        refine ih _ fun j hj => ?_
        by_cases hj' : j = i
        · subst j; rw [Function.update_self]; exact ⟨a,rfl⟩
        rw [Function.update_of_ne hj']
        exact k j (by simp [hj,hj'])
      simpa using on_nodes E (h i z) b (z i)
  exact t univ x (fun i hi => (hi (mem_univ _)).elim)

omit [Fintype F] in
/-- A finite linear combination of legal functions is legal. -/
theorem combine {I : Type} [Fintype I] {u : I → Point F → F}
    (h : ∀ i, Legal (u i)) (a : I → F) :
    Legal (fun x => ∑ i, u i x*a i) := by
  intro x s
  exact Degree.sum (v:=fun i t => u i (x+t • direction s)*a i)
    fun i => (h i x s).mul (Degree.const 0 _)

/-- Matrix of the determinant labels evaluated at the charted grid points. -/
def evaluations (s : Fin 18 ↪ F) : Matrix Grid Exponent F :=
  Matrix.of fun i a => label a (chart s (grid E i))

/-- Restricting the label family to this grid preserves linear independence. -/
theorem free (s : Fin 18 ↪ F) (q : Fintype.card F = 2^18) :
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

/-! A full-column-rank matrix has
a set of rows of any size up to that rank, on which the evaluation
map is onto. Index the rows without adding information to a prompt. -/
section
open Matrix

/-- Select as many rows as required up to the column rank and realize arbitrary values there
(sec:directions). -/
theorem select {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (M : Matrix A B F) (h : LinearIndependent F M.col)
    (k : Fintype.card C ≤ Fintype.card B) :
    ∃ p : C ↪ A, Function.Surjective (fun c : B → F => fun i => (M *ᵥ c) (p i)) := by
  obtain ⟨T,t,ht,e,b⟩ := exists_linearIndependent' F M.row
  letI := Fintype.ofInjective t ht
  have r : M.rank = Fintype.card B := by
    rw [← rank_transpose]
    exact LinearIndependent.rank_matrix (M:=Mᵀ) (by simpa using h)
  have z : Fintype.card B = Fintype.card T := by
    rw [← r,rank_eq_finrank_span_row,← e]
    exact finrank_span_eq_card b
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le (k.trans_eq z)
  let p := i.trans (⟨t,ht⟩ : T ↪ A)
  let N := M.submatrix p id
  have hN : LinearIndependent F N.row := b.comp i i.injective
  have full : Function.Surjective N.mulVecLin := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fintype_fun_eq_card]
    exact hN.rank_matrix
  exact ⟨p,full⟩

open Lists Adjacent

/-- Choose grid positions encoding every record by a legal label (sec:directions). -/
theorem capacity [Fintype F] (s : Fin 18 ↪ F) (E : Fin 15 ↪ F)
    (q : Fintype.card F = 2^18) : ∃ p, Capacity s E p := by
  have k : Fintype.card Cell ≤ Fintype.card Exponent := by
    rw [Adjacent.count,Fintype.card_fin]
    decide
  obtain ⟨p,hp⟩ := select _ (free E s q) k
  refine ⟨p,fun v => ?_⟩
  obtain ⟨c,rfl⟩ := hp v
  exact ⟨⟨_,combine legal c⟩,rfl⟩

end

/-! Dinur/paper/costpacked.tex and costscaleprice.tex. The full result
once the cubic game and local decoder are supplied over the same field. -/
open Lists Signal Connes.Dinur.BridgeJoin

variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Fintype F] [DecidableEq F]
variable [CharP F 2] [Nonempty X] (g : Source X Y I J F)

include g in
/-- sec:scaleprice. Choose the information set and capacity injection for the cubic source. -/
theorem from_source_trial (n : Sizes X Y F) (s : Fin 18 ↪ F) (b : Bundle F)
    (h : b.Recovers s) :
    HasTrial := by
  obtain ⟨E⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 15) ≤ Fintype.card F by rw [n.field,Fintype.card_fin]; decide)
  obtain ⟨p,hp⟩ := capacity s E n.field
  exact g.finish_trial s E p b n hp h

end MIPStar.GapFormal.ScalePrice.Codes
