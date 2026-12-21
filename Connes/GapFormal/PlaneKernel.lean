import Connes.GapFormal.DecodeTau
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! costlines.tex, lem:planes. Bivariate polynomials and the two orientations. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Plane
open Wire Finset Polynomial Polynomial.Bivariate
open scoped Classical Polynomial
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] {a b d m n : ℕ}

/-- Degree in the first variable computed by exchanging variables. -/
def dx (p : F[X][Y]) := (swap p).natDegree
/-- Degree in the second variable. -/
def dy (p : F[X][Y]) := p.natDegree
/-- Specialize the second variable to obtain a row polynomial. -/
def row (p : F[X][Y]) (y : F) := p.eval (C y)

/-- Exchanging the two variables twice fixes the polynomial. -/
lemma swap_twice (p : F[X][Y]) : swap (swap p) = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,hp,hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_mul,map_pow,map_pow,
      swap_C,swap_map_C,swap_Y,swap_X]

/-- Variable exchange interchanges the two degree bounds. -/
lemma dx_swap (p : F[X][Y]) : dx (swap p) = dy p := by rw [dx,swap_twice,dy]

/-- Evaluate a row after swapping the two coordinates. -/
lemma swap_eval (p : F[X][Y]) (x y : F) : (row (swap p) x).eval y = (row p y).eval x := by
  have i := aevalAeval_swap y x p
  rw [coe_aevalAeval_eq_evalEval,coe_aevalAeval_eq_evalEval] at i
  exact i

/-- Express row specialization by mapping the coefficients of the swapped polynomial. -/
lemma row_eq (p : F[X][Y]) (y : F) : row p y = (swap p).map (evalRingHom y) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [row,eval_add,map_add,Polynomial.map_add,← hp,← hq]; rfl
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,row,eval_mul,eval_C,eval_pow,eval_X,
      map_mul,map_pow,swap_C,swap_Y,Polynomial.map_mul,Polynomial.map_pow,
      Polynomial.map_C,coe_evalRingHom,eval_X]
    congr 1
    ext i
    rw [coeff_map,coeff_map,coe_evalRingHom,eval_C]

/-- Each row has degree bounded by the first degree. -/
lemma row_degree (p : F[X][Y]) (y : F) : (row p y).natDegree ≤ dx p := by
  rw [row_eq]
  exact natDegree_map_le

/-! The number of identically zero slices. -/
section

/-- Convert a natural degree bound to a polynomial degree bound. -/
lemma degree_small {R : Type} [CommRing R] {p : R[X]} (h : p.natDegree < n) :
    p.degree < ↑n := degree_le_natDegree.trans_lt (by exact_mod_cast h)

/-- A polynomial with too many zero rows vanishes. -/
lemma rows_zero (S : Finset F) (p : F[X][Y]) (h : dy p < #S)
    (e : ∀ y ∈ S, row p y = 0) : p = 0 :=
  eq_zero_of_degree_lt_of_eval_index_eq_zero S
    (C_injective (R:=F)).injOn (degree_small h) e

variable [Fintype F]

/-- Parameters at which the entire row vanishes. -/
def killed (p : F[X][Y]) := univ.filter fun y => row p y = 0

/-- Count the zero rows of a nonzero polynomial. -/
lemma killed_le {p : F[X][Y]} (h : p ≠ 0) : #(killed p) ≤ dy p := by
  by_contra! k
  exact h (rows_zero (killed p) p k (fun _ u => (mem_filter.mp u).2))

/-- Sufficiently many equal rows identify two bounded polynomials. -/
lemma rows_equal {p q : F[X][Y]} (hp : dy p < Fintype.card F)
    (hq : dy q < Fintype.card F) (h : ∀ y, row p y = row q y) : p = q := by
  rw [← sub_eq_zero]
  refine rows_zero univ _ ?_ ?_
  · rw [card_univ]
    exact natDegree_sub_le _ _ |>.trans_lt (max_lt hp hq)
  · intro y _
    rw [row,eval_sub,sub_eq_zero]
    exact h y

/-- Evaluation on the whole field identifies short univariate polynomials. -/
lemma same {p q : F[X]} (hp : p.natDegree < Fintype.card F)
    (hq : q.natDegree < Fintype.card F) (h : ∀ x, p.eval x = q.eval x) : p = q :=
  eq_of_degrees_lt_of_eval_finset_eq univ (degree_small (by rwa [card_univ]))
    (degree_small (by rwa [card_univ])) (fun x _ => h x)

end

/-! costlines.tex. Rectangular coefficient arrays for finite counting (sec:planes). -/
section

section
variable {R : Type} [CommRing R]

/-- Form a univariate polynomial from a bounded coefficient vector. -/
def pack (v : Fin n → R) := ∑ i, C (v i)*X^i.val

/-- Read back any packed coefficient. -/
lemma pack_coeff (v : Fin n → R) (i : Fin n) :
    (pack v).coeff i.val = v i := by
  simp only [pack,finset_sum_coeff,coeff_C_mul_X_pow,Fin.val_inj]
  simp

/-- Packing a coefficient vector is injective. -/
lemma pack_inj : Function.Injective (@pack n R _) := by
  intro v w e
  exact funext fun i => (pack_coeff v i).symm.trans ((congrArg
    (fun p : R[X] => p.coeff i.val) e).trans (pack_coeff w i))

/-- Bound the degree by the length of the coefficient vector. -/
lemma pack_degree (v : Fin n → R) (h : 0 < n) : (pack v).natDegree < n := by
  refine Nat.lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n:=n-1) ?_) (by omega)
  intro i _
  exact natDegree_C_mul_X_pow_le _ _ |>.trans (by omega)

end

/-- Rectangular table of coefficients over the field. -/
abbrev Table (F : Type) (n m : ℕ) := Fin m → Fin n → F

/-- Pack the table into a bivariate polynomial. -/
def block (v : Table F n m) : F[X][Y] := pack (fun i => pack (v i))

/-- Bivariate coefficient packing is injective. -/
lemma block_inj : Function.Injective (block (F:=F) (n:=n) (m:=m)) := by
  intro v w h
  have i : (fun j => pack (v j)) = fun j => pack (w j) := pack_inj h
  exact funext fun j => pack_inj (congrFun i j)

/-- The row count bounds the second degree. -/
lemma block_y (v : Table F n m) (h : 0 < m) : dy (block v) < m :=
  pack_degree _ h

/-- The column count bounds the first degree. -/
lemma block_x (v : Table F n m) (h : 0 < n) : dx (block v) < n := by
  rw [dx,block,pack,map_sum]
  refine Nat.lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n:=n-1) ?_) (by omega)
  intro i _
  rw [map_mul,map_pow,swap_C,swap_Y]
  refine natDegree_mul_le.trans ?_
  rw [← C_pow,natDegree_C,add_zero]
  exact natDegree_map_le.trans (Nat.le_sub_one_of_lt (pack_degree (v i) h))

end

/-! A nonzero polynomial vanishing at the error set. -/
section

/-- Bound the first degree of a difference. -/
lemma dx_sub (p q : F[X][Y]) : dx (p-q) ≤ max (dx p) (dx q) := by
  rw [dx,map_sub]
  exact natDegree_sub_le _ _

/-- Bound the second degree of a difference. -/
lemma dy_sub (p q : F[X][Y]) : dy (p-q) ≤ max (dy p) (dy q) :=
  natDegree_sub_le _ _

variable [Fintype F]

/-- Count the rectangular coefficient tables over a finite field. -/
lemma table_card (F : Type) [Fintype F] (n m : ℕ) :
    Fintype.card (Table F n m) = Fintype.card F ^ (n*m) := by
  simp only [Table,Fintype.card_fun,Fintype.card_fin,pow_mul]

/-- One homogeneous linear condition per bad grid cell. -/
theorem locator (S : Finset (F × F)) (h : #S < (a+1)*(b+1)) :
    ∃ U : F[X][Y], U ≠ 0 ∧ dx U ≤ a ∧ dy U ≤ b ∧
      ∀ z ∈ S, (row U z.2).eval z.1 = 0 := by
  let f : Table F (a+1) (b+1) → S → F := fun v i => (row (block v) i.val.2).eval i.val.1
  have i : Fintype.card (S → F) < Fintype.card (Table F (a+1) (b+1)) := by
    rw [table_card,Fintype.card_fun,Fintype.card_coe]
    exact pow_lt_pow_right₀ (Fintype.one_lt_card_iff_nontrivial.mpr inferInstance) h
  obtain ⟨v,w,k,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f i
  refine ⟨block v-block w,sub_ne_zero.mpr (block_inj.ne k),?_,?_,?_⟩
  · exact (dx_sub _ _).trans (max_le (Nat.le_of_lt_succ (block_x v (by omega)))
      (Nat.le_of_lt_succ (block_x w (by omega))))
  · exact (dy_sub _ _).trans (max_le (Nat.le_of_lt_succ (block_y v (by omega)))
      (Nat.le_of_lt_succ (block_y w (by omega))))
  · intro z hz
    rw [row,eval_sub,eval_sub,sub_eq_zero]
    exact congrFun e ⟨z,hz⟩

end

/-! Interpolating polynomial-valued data in the second axis (sec:planes). -/
section
variable (E : Fin (m+1) ↪ F) (u : F → F[X])

/-- Interpolate polynomial rows in the second coordinate. -/
def glue : F[X][Y] :=
  ∑ i, C (u (E i))*(Lagrange.basis univ E i).map C

/-- Control the degree in the interpolation variable. -/
lemma glue_deg_y : dy (glue E u) ≤ m := by
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_mul_le.trans ?_
  rw [natDegree_C,zero_add]
  refine natDegree_map_le.trans ?_
  rw [Lagrange.natDegree_basis E.injective.injOn (mem_univ _),card_univ,Fintype.card_fin]
  omega

/-- Interpolation preserves the degree bound on the supplied rows. -/
lemma glue_deg_x (h : ∀ y, (u y).natDegree ≤ n) : dx (glue E u) ≤ n := by
  rw [dx,glue,map_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  rw [map_mul,swap_C,swap_map_C]
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C,add_zero]
  exact natDegree_map_le.trans (h _)

/-- Recover the prescribed row at each interpolation node. -/
lemma glue_row (i : Fin (m+1)) : row (glue E u) (E i) = u (E i) := by
  simp only [row,glue,eval_finset_sum,eval_mul,eval_C,eval_map_apply]
  rw [sum_eq_single i]
  · rw [Lagrange.eval_basis_self E.injective.injOn (mem_univ _),map_one,mul_one]
  · intro j _ h
    rw [Lagrange.eval_basis_of_ne h (mem_univ _),map_zero,mul_zero]
  · simp

end

/-! Written grid equations imply polynomial identities on both axes. -/
section
variable [Fintype F] (u v : F → F[X])
    (hu : ∀ y, (u y).natDegree ≤ n) (hv : ∀ x, (v x).natDegree ≤ m)
    (e : ∀ x y, (u y).eval x = (v x).eval y)

omit [Fintype F] in
include hv e in
/-- Compatibility on the grid also recovers each column (sec:planes). -/
lemma glue_col (E : Fin (m+1) ↪ F) (x : F) : row (swap (glue E u)) x = v x := by
  have k := (row_degree (swap (glue E u)) x).trans
    ((dx_swap _).le.trans (glue_deg_y E u))
  apply eq_of_degrees_lt_of_eval_index_eq univ E.injective.injOn
  · apply degree_small
    rw [card_univ,Fintype.card_fin]
    omega
  · apply degree_small
    rw [card_univ,Fintype.card_fin]
    exact Nat.lt_succ_of_le (hv x)
  intro i _
  rw [swap_eval,glue_row,e]

include hu hv e in
/-- Construct a common bounded polynomial for agreeing rows and columns (sec:planes). -/
theorem common (hn : n < Fintype.card F) (hm : m < Fintype.card F) :
    ∃ H : F[X][Y], dx H ≤ n ∧ dy H ≤ m ∧
      (∀ y, row H y = u y) ∧ (∀ x, row (swap H) x = v x) := by
  obtain ⟨E⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (m+1)) ≤ Fintype.card F by rw [Fintype.card_fin]; omega)
  refine ⟨glue E u,glue_deg_x E u hu,glue_deg_y E u,fun y => ?_,glue_col u v hv e E⟩
  apply same (((row_degree _ _).trans (glue_deg_x E u hu)).trans_lt hn) ((hu y).trans_lt hn)
  intro x
  rw [← swap_eval,glue_col u v hv e E,e]

end

/-! Interpolation after multiplying by a locator. -/
section
variable (r c : F → F[X])

/-- Grid cells where the proposed row and column disagree. -/
def bad [Fintype F] : Finset (F × F) :=
  univ.filter fun z => (r z.2).eval z.1 ≠ (c z.1).eval z.2

/-- Uniform degree bound on a family of row polynomials. -/
def Bounds (d : ℕ) (r : F → F[X]) : Prop := ∀ y, (r y).natDegree ≤ d

/-- Require equality after multiplication by the specialized locator. -/
def Agrees (U H : F[X][Y]) (r : F → F[X]) : Prop :=
  ∀ y, row H y = row U y * r y

/-- Bound the row degree after multiplication by a locator. -/
lemma times_degree {U : F[X][Y]} (h : dx U ≤ a) (k : Bounds d r) (y : F) :
    (row U y * r y).natDegree ≤ a+d :=
  natDegree_mul_le.trans (Nat.add_le_add ((row_degree _ _).trans h) (k y))

variable [Fintype F]

/-- Construct a common interpolant for both families multiplied by a nonzero locator. -/
theorem multiplied (hr : Bounds d r) (hc : Bounds d c) (ha : a+d < Fintype.card F)
    (hb : b+d < Fintype.card F) (h : #(bad r c) < (a+1)*(b+1)) :
    ∃ U H : F[X][Y], U ≠ 0 ∧ dx U ≤ a ∧ dy U ≤ b ∧ dx H ≤ a+d ∧ dy H ≤ b+d ∧
      Agrees U H r ∧ Agrees (swap U) (swap H) c := by
  obtain ⟨U,u,i,j,k⟩ := locator _ h
  have e (x y : F) : (row U y * r y).eval x = (row (swap U) x * c x).eval y := by
    rw [eval_mul,eval_mul,swap_eval]
    by_cases v : (r y).eval x = (c x).eval y
    · rw [v]
    have z : (row U y).eval x = 0 := k (x,y) (mem_filter.mpr ⟨mem_univ _,v⟩)
    rw [z,zero_mul,zero_mul]
  obtain ⟨H,w,t,l,m⟩ := common _ _ (times_degree r i hr)
    (times_degree c ((dx_swap U).le.trans j) hc) e ha hb
  exact ⟨U,H,u,i,j,w,t,l,m⟩

end

/-! costprofile.tex, eq:asym. Cancellation and effective bidegrees. -/
variable {P J G : F[X][Y]}

/-- Cancel the common polynomial factor of the locator and interpolant. -/
lemma split (U H : F[X][Y]) (h : U ≠ 0) :
    ∃ G P J : F[X][Y], G ≠ 0 ∧ P ≠ 0 ∧ IsRelPrime P J ∧ U = G*P ∧ H = G*J := by
  letI := UniqueFactorizationMonoid.toGCDMonoid F[X][Y]
  obtain ⟨p,j,u,v,k⟩ := extract_gcd U H
  have n : gcd U H * p ≠ 0 := u ▸ h
  exact ⟨gcd U H,p,j,left_ne_zero_of_mul n,right_ne_zero_of_mul n,
    gcd_isUnit_iff_isRelPrime.mp k,u,v⟩

/-- Relative primality survives swapping the variables. -/
lemma flip_prime (h : IsRelPrime P J) : IsRelPrime (swap P) (swap J) := by
  intro z hz hy
  have i := map_dvd swap hz
  have j := map_dvd swap hy
  rw [swap_twice] at i j
  simpa only [swap_twice] using (h i j).map swap

/-- Effective first degree after allowing for the answer degree. -/
def width (P J : F[X][Y]) (d : ℕ) := max (dx P) (dx J-d)
/-- Effective second degree after allowing for the answer degree. -/
def height (P J : F[X][Y]) (d : ℕ) := max (dy P) (dy J-d)

/-- The width after swapping equals the original height. -/
lemma flip_width : width (swap P) (swap J) d = height P J d := by
  rw [width,dx_swap,dx_swap,height]

/-- The height after swapping equals the original width. -/
lemma flip_height : height (swap P) (swap J) d = width P J d := rfl

/-- The first degrees add under nonzero multiplication. -/
lemma dx_product (p : G ≠ 0) (q : P ≠ 0) : dx (G*P) = dx G + dx P := by
  rw [dx,map_mul,natDegree_mul (map_ne_zero_iff _ swap.injective |>.mpr p)
    (map_ne_zero_iff _ swap.injective |>.mpr q)]
  rfl

/-! costprofile.tex. Allow the numerator to determine the effective width or height. -/

/-- A nonzero polynomial remains nonzero under variable exchange (prop:collision). -/
lemma swapped {p : F[X][Y]} (h : p ≠ 0) : swap p ≠ 0 :=
  (map_ne_zero_iff _ swap.injective).mpr h

/-- Account for the canceled factor in the remaining height bound (prop:collision). -/
lemma height_le (g : G ≠ 0) (p : P ≠ 0) (h : dy (G*P) ≤ b) (j : dy (G*J) ≤ b+d) :
    dy G + height P J d ≤ b := by
  unfold height dy at *
  rw [natDegree_mul g p] at h
  by_cases z : J = 0
  · rw [z,natDegree_zero]
    omega
  rw [natDegree_mul g z] at j
  omega

/-- Account for the canceled factor in the remaining width bound (prop:collision). -/
lemma width_le (g : G ≠ 0) (p : P ≠ 0) (h : dx (G*P) ≤ a) (j : dx (G*J) ≤ a+d) :
    dx G + width P J d ≤ a := by
  rw [← flip_height]
  refine height_le (swapped g) (swapped p) ?_ ?_
  · rw [← map_mul]; exact h
  · rw [← map_mul]; exact j

/-- Divisibility bounds first degrees for a nonzero multiple (prop:collision). -/
lemma x_dvd {U V : F[X][Y]} (h : U ∣ V) (v : V ≠ 0) : dx U ≤ dx V :=
  natDegree_le_of_dvd (map_dvd swap h) (swapped v)

/-- Zero effective width bounds both first degrees (prop:collision). -/
lemma width_zero (h : width P J d = 0) : dx P = 0 ∧ dx J ≤ d := by
  unfold width at h
  omega

/-- Zero effective height bounds both second degrees (prop:collision). -/
lemma height_zero (h : height P J d = 0) : dy P = 0 ∧ dy J ≤ d := by
  unfold height at h
  omega

/-! Injectivity after cancellation without a resultant. -/

/-- The bounded linear combination of the coprime pair has trivial kernel. -/
lemma kernel (p : P ≠ 0) (c : IsRelPrime P J) {U V : F[X][Y]}
    (u : dx U < width P J d+d) (v : dx V < width P J d) (h : U*P+V*J = 0) :
    U = 0 ∧ V = 0 := by
  have e : V*J = -(U*P) := eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)
  have i : P ∣ V := c.dvd_of_dvd_mul_right (by
    rw [e]
    exact dvd_neg.mpr (dvd_mul_left _ _))
  by_cases z : V = 0
  · rw [z,zero_mul,add_zero] at h
    exact ⟨(mul_eq_zero.mp h).resolve_right p,z⟩
  have t := x_dvd i z
  unfold width at v u
  have k : J ≠ 0 := by
    intro r
    rw [r] at v
    have s : dx (0 : F[X][Y]) = 0 := by rw [dx,map_zero,natDegree_zero]
    omega
  have y : U ≠ 0 := by
    intro r
    rw [r,zero_mul,zero_add] at h
    exact mul_ne_zero z k h
  have w : J ∣ U := c.symm.dvd_of_dvd_mul_right (by
    rw [eq_neg_of_add_eq_zero_left h]
    exact dvd_neg.mpr (dvd_mul_left _ _))
  have j := x_dvd w y
  omega

/-- Bound the second degree of the same linear combination. -/
lemma height_product {U V : F[X][Y]} (u : dy U + height P J d < n)
    (v : dy V + (height P J d+d) < n) : dy (U*P+V*J) < n := by
  refine natDegree_add_le _ _ |>.trans_lt (max_lt
    (natDegree_mul_le.trans_lt ?_) (natDegree_mul_le.trans_lt ?_))
  all_goals unfold height dy at u v; omega

end MIPStar.GapFormal.ScalePrice.Plane
