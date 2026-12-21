import Connes.GapFormal.PlaneKernel

/-! costprofile.tex, eq:asym. Encode short univariate polynomials by their coefficients. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Plane
open Wire Finset Polynomial Polynomial.Bivariate
open scoped Classical Polynomial
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] {a b d m n : ℕ}

/-- Record the first coefficients of a univariate polynomial. -/
def cut (n : ℕ) (p : F[X]) (i : Fin n) := p.coeff i.val

/-- Short coefficient records identify polynomials below the cutoff degree. -/
lemma cut_inj {p q : F[X]} (hp : p.natDegree < n) (hq : q.natDegree < n)
    (h : cut n p = cut n q) : p = q := by
  ext i
  by_cases k : i < n
  · exact congrFun h ⟨i,k⟩
  rw [coeff_eq_zero_of_natDegree_lt (hp.trans_le (le_of_not_gt k)),
    coeff_eq_zero_of_natDegree_lt (hq.trans_le (le_of_not_gt k))]

/-- Specialize the two test polynomials and combine using the row answer. -/
def project (r : F → F[X]) (U V : F[X][Y]) (y : F) := row U y + row V y * r y

/-- Bound the degree of the specialized combination. -/
lemma project_deg {r : F → F[X]} (hr : Bounds d r) {U V : F[X][Y]}
    (u : dx U < n+d) (v : dx V < n) (y : F) :
    (project r U V y).natDegree < n+d := by
  exact (natDegree_add_le _ _).trans_lt (max_lt ((row_degree _ _).trans_lt u)
    (natDegree_mul_le.trans_lt (Nat.add_lt_add_of_lt_of_le
      ((row_degree _ _).trans_lt v) (hr y))))

/-- Equal projected answers give a vanishing combination for the differences. -/
lemma project_diff {r : F → F[X]} {U V A B : F[X][Y]} {y : F}
    (h : project r U V y = project r A B y) :
    project r (U-A) (V-B) y = 0 := by
  simp only [project,row,eval_sub,sub_mul] at h ⊢
  linear_combination h

/-! costprofile.tex. Why retaining the second input only on killed slices suffices. -/
section
variable {P J G : F[X][Y]}

section

/-- Specializing a row preserves multiplication (prop:collision). -/
lemma row_mul (p q : F[X][Y]) (y : F) : row (p*q) y = row p y * row q y :=
  eval_mul

/-- Specializing a row preserves addition (prop:collision). -/
lemma row_add (p q : F[X][Y]) (y : F) : row (p+q) y = row p y + row q y :=
  eval_add

/-- Specializing a row preserves subtraction (prop:collision). -/
lemma row_sub (p q : F[X][Y]) (y : F) : row (p-q) y = row p y - row q y :=
  eval_sub p q (C y)

variable {r : F → F[X]}

/-- Cancel the common factor on an unexceptional row (prop:collision). -/
lemma reduce_row (k : Agrees (G*P) (G*J) r) {y : F} (h : row G y ≠ 0) :
    row J y = row P y * r y := by
  have e := k y
  rw [row_mul,row_mul,mul_assoc] at e
  exact mul_left_cancel₀ h e

/-- The projected combination forces a zero row including on the exceptional set
(prop:collision). -/
lemma project_null (k : Agrees (G*P) (G*J) r) {U V : F[X][Y]} {y : F}
    (h : project r U V y = 0) (e : row G y = 0 → row V y = 0) :
    row (U*P + V*J) y = 0 := by
  rw [row_add,row_mul,row_mul]
  by_cases z : row G y = 0
  · rw [project,e z,zero_mul,add_zero] at h
    rw [h,e z,zero_mul,zero_mul,add_zero]
  rw [reduce_row k z]
  unfold project at h
  linear_combination row P y * h

end

/-! Compressed records for the bidegree dimension inequality. -/
variable [Fintype F] {r : F → F[X]}

/-- Compressed data with extra coefficients only for rows killed by the common factor
(prop:collision). -/
abbrev Record (G : F[X][Y]) (n d : ℕ) :=
  (F → Fin (n+d) → F) × (↥(killed G) → Fin n → F)

/-- Record the projected combinations and the required extra coefficients (prop:collision). -/
def record (G : F[X][Y]) (r : F → F[X]) (n d : ℕ) (U V : F[X][Y]) :
    Record G n d :=
  (fun y => cut (n+d) (project r U V y),fun y => cut n (row V y.val))

/-- Equal compressed records force a vanishing row of the difference combination
(prop:collision). -/
lemma same_record (k : Agrees (G*P) (G*J) r) (hr : Bounds d r) {U V A B : F[X][Y]}
    (u : dx U < n+d) (v : dx V < n) (a : dx A < n+d) (b : dx B < n)
    (e : record G r n d U V = record G r n d A B) (y : F) :
    row ((U-A)*P + (V-B)*J) y = 0 := by
  apply project_null k
  · exact project_diff (cut_inj (project_deg hr u v y) (project_deg hr a b y)
      (congrFun (congrArg Prod.fst e) y))
  · intro s
    rw [row_sub,sub_eq_zero]
    exact cut_inj ((row_degree _ _).trans_lt v) ((row_degree _ _).trans_lt b)
      (congrFun (congrArg Prod.snd e) ⟨y,mem_filter.mpr ⟨mem_univ _,s⟩⟩)

/-! Inject the pair of arrays into the compressed record. -/

/-- Pair of rectangular coefficient arrays for the counting argument (prop:collision). -/
abbrev Domain (F : Type) [Fintype F] (n m d : ℕ) :=
  Table F (n+d) (Fintype.card F-m) × Table F n (Fintype.card F-(m+d))

/-- Map the packed polynomial pair to its compressed record (prop:collision). -/
def encode (G : F[X][Y]) (r : F → F[X]) (n m d : ℕ)
    (x : Domain F n m d) : Record G n d :=
  record G r n d (block x.1) (block x.2)

/-- The compressed data determine both coefficient arrays (prop:collision). -/
theorem encode_inj (p : P ≠ 0) (c : IsRelPrime P J) (k : Agrees (G*P) (G*J) r)
    (hr : Bounds d r) (i : 0 < width P J d) (j : height P J d + d < Fintype.card F) :
    Function.Injective (encode G r (width P J d) (height P J d) d) := by
  intro v w h
  have vx := block_x v.1 (by omega)
  have wx := block_x w.1 (by omega)
  have vy := block_x v.2 i
  have wy := block_x w.2 i
  have e := same_record k hr vx vy wx wy h
  have a := (dy_sub _ _).trans_lt (max_lt (block_y v.1 (by omega)) (block_y w.1 (by omega)))
  have b := (dy_sub _ _).trans_lt (max_lt (block_y v.2 (by omega)) (block_y w.2 (by omega)))
  have z : (block v.1-block w.1)*P + (block v.2-block w.2)*J = 0 := by
    refine rows_zero univ _ ?_ (fun y _ => e y)
    rw [card_univ]
    exact height_product (d:=d) (by omega) (by omega)
  have u := kernel p c ((dx_sub _ _).trans_lt (max_lt vx wx))
    ((dx_sub _ _).trans_lt (max_lt vy wy)) z
  exact Prod.ext (block_inj (sub_eq_zero.mp u.1)) (block_inj (sub_eq_zero.mp u.2))

end

/-! Count the coefficient records. -/
section
variable [Fintype F] {G : F[X][Y]} {r : F → F[X]}

/-- Count the projected records including the exceptional rows. -/
lemma record_card :
    Fintype.card (Record G n d) =
      Fintype.card F ^ ((n+d)*Fintype.card F+n*#(killed G)) := by
  simp only [Record,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,
    pow_add,pow_mul]

omit [Field F] in
/-- Count the two source arrays. -/
lemma domain_card :
    Fintype.card (Domain F n m d) =
      Fintype.card F ^ ((n+d)*(Fintype.card F-m)+n*(Fintype.card F-(m+d))) := by
  unfold Domain
  rw [Fintype.card_prod,table_card,table_card,pow_add]

/-- Compare the two dimensions by injectivity over the finite field. -/
lemma count (i : Function.Injective (encode G r n m d)) :
    (n+d)*(Fintype.card F-m)+n*(Fintype.card F-(m+d)) ≤
      (n+d)*Fintype.card F+n*#(killed G) := by
  have k := Fintype.card_le_of_injective _ i
  rw [domain_card,record_card] at k
  by_contra! t
  exact (pow_lt_pow_right₀ (Fintype.one_lt_card_iff_nontrivial.mpr inferInstance) t).not_ge k

/-- Rearrange the dimension comparison using the bound on killed rows. -/
lemma simplify_count {q k : ℕ} (h : m+d < q) (e : k+m ≤ b)
    (z : (n+d)*(q-m)+n*(q-(m+d)) ≤ (n+d)*q+n*k) :
    n*q ≤ n*b + n*m + d*(n+m) := by
  have u : q-m+m = q := by omega
  have v : q-(m+d)+(m+d) = q := by omega
  linarith only [z,congrArg (fun t => (n+d)*t) u,congrArg (fun t => n*t) v,
    Nat.mul_le_mul_left n e]

end

/-! The two dimension comparisons force both degrees to vanish. -/

/-- Numerical margins needed for the two dimension comparisons. -/
structure Margin (q a b d : ℕ) : Prop where
  short : 2*a+d < q
  tall : b+d < q
  det : d*(a+d) < (q-(2*a+d))*(q-(b+d))

/-- The asymmetric inequalities force both effective dimensions to vanish. -/
lemma vanish {q : ℕ} (h : Margin q a b d) (i : n ≤ a)
    (x : n*q ≤ n*b+n*m+d*(n+m)) (y : m*q ≤ m*a + m*n + d*(m+n)) :
    n = 0 ∧ m = 0 := by
  let u := q-(2*a+d)
  let v := q-(b+d)
  have t : 0 < u := Nat.sub_pos_of_lt h.short
  have k : u+(2*a+d) = q := Nat.sub_add_cancel h.short.le
  have l : v+(b+d) = q := Nat.sub_add_cancel h.tall.le
  have f : n*v ≤ m*(a+d) := by
    linarith only [x,congrArg (fun z => n*z) l,Nat.mul_le_mul_right m i]
  have g : m*u ≤ d*n := by
    linarith only [y,congrArg (fun z => m*z) k,Nat.mul_le_mul_left m i]
  have e : n = 0 := by
    by_contra! p
    have z : n*(d*(a+d)) < n*(u*v) := Nat.mul_lt_mul_of_pos_left h.det (by omega)
    linarith only [z,Nat.mul_le_mul_right u f,Nat.mul_le_mul_right (a+d) g]
  rw [e,mul_zero,nonpos_iff_eq_zero,mul_eq_zero] at g
  exact ⟨e,g.resolve_right t.ne'⟩

/-! Slice count applied once in each orientation. -/
section
variable {P J G : F[X][Y]}

section
variable [Fintype F] {r c : F → F[X]}

/-- Derive the width inequality by counting the encoded row data (prop:collision). -/
theorem dimension (g : G ≠ 0) (p : P ≠ 0) (k : IsRelPrime P J)
    (hr : Bounds d r) (u : Agrees (G*P) (G*J) r)
    (i : dy G + height P J d ≤ b) (h : b+d < Fintype.card F) :
    width P J d*Fintype.card F ≤ width P J d*b + width P J d*height P J d +
      d*(width P J d+height P J d) := by
  rcases Nat.eq_zero_or_pos (width P J d) with z|z
  · rw [z,zero_mul]; exact Nat.zero_le _
  have j : height P J d+d < Fintype.card F := by omega
  exact simplify_count j ((Nat.add_le_add_right (killed_le g) _).trans i)
    (count (encode_inj p k u hr z j))

/-- Use the comparison in both orientations to eliminate width and height (prop:collision). -/
theorem two_axes (g : G ≠ 0) (p : P ≠ 0) (k : IsRelPrime P J)
    (hr : Bounds d r) (hc : Bounds d c) (u : Agrees (G*P) (G*J) r)
    (v : Agrees (swap (G*P)) (swap (G*J)) c)
    (i : dx G + width P J d ≤ a) (j : dy G + height P J d ≤ b)
    (h : Margin (Fintype.card F) a b d) :
    width P J d = 0 ∧ height P J d = 0 := by
  rw [map_mul,map_mul] at v
  have l := dimension (swapped g) (swapped p) (flip_prime k) hc v
    (b:=a) (by rw [flip_height]; exact i) (by have t := h.short; omega)
  rw [flip_width,flip_height] at l
  exact vanish h (by omega) (dimension g p k hr u j h.tall) l

end

/-! Recover polynomial slices by dividing by the constant denominator. -/

/-- A nonzero polynomial of zero bidegree is a nonzero field constant (prop:collision). -/
lemma constant (h : P ≠ 0) (x : dx P = 0) (y : dy P = 0) :
    ∃ k : F, k ≠ 0 ∧ P = C (C k) := by
  obtain ⟨p,e⟩ : ∃ p : F[X], P = C p := ⟨_,eq_C_of_natDegree_eq_zero y⟩
  have v := row_degree P 0
  rw [x,e,row,eval_C] at v
  have t := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero v)
  have u := e.trans (congrArg C t)
  refine ⟨_,?_,u⟩
  intro i
  rw [i,map_zero,map_zero] at u
  exact h u

/-- Divide each numerator row by the constant denominator (prop:collision). -/
def quotient (J : F[X][Y]) (k y : F) := C k⁻¹ * row J y

/-- The quotient rows have the required degree bound (prop:collision). -/
lemma quotient_degree (h : dx J ≤ d) (k : F) : Bounds d (quotient J k) := by
  intro y
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C,zero_add]
  exact (row_degree J y).trans h

/-- On an unexceptional row the quotient gives the proposed answer (prop:collision). -/
lemma good_row {r : F → F[X]} {k : F} (hk : k ≠ 0)
    (h : Agrees (G*C (C k)) (G*J) r) {y : F} (e : row G y ≠ 0) :
    quotient J k y = r y := by
  rw [quotient,reduce_row h e,row,eval_C,← mul_assoc,← map_mul,inv_mul_cancel₀ hk,
    map_one,one_mul]

/-- The two quotient orientations agree at every cell (prop:collision). -/
lemma compatible (J : F[X][Y]) (k x y : F) :
    (quotient J k y).eval x = (quotient (swap J) k x).eval y := by
  simp only [quotient,eval_mul,eval_C,swap_eval]

end

/-! costprofile.tex, eq:asym and costlines.tex, lem:planes. -/
variable [Fintype F]

/-- Rows where the two polynomial families differ. -/
def exceptional (r s : F → F[X]) := univ.filter fun y => r y ≠ s y

/-- The number of differing rows is bounded by the degree of the canceled factor. -/
lemma except_le {G J : F[X][Y]} {r : F → F[X]} {k : F} (hk : k ≠ 0)
    (h : Agrees (G*C (C k)) (G*J) r) (g : G ≠ 0) :
    #(exceptional r (quotient J k)) ≤ dy G := by
  refine le_trans (card_le_card ?_) (killed_le g)
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_contra e
  exact (mem_filter.mp hi).2 (good_row hk h e).symm

/-- Asymmetric locator with exact integer margins. -/
theorem asymmetric {r c : F → F[X]} (hr : Bounds d r) (hc : Bounds d c)
    (h : Margin (Fintype.card F) a b d) (e : #(bad r c) < (a+1)*(b+1)) :
    ∃ s t : F → F[X], Bounds d s ∧ Bounds d t ∧
      (∀ x y, (s y).eval x = (t x).eval y) ∧
      #(exceptional r s) ≤ b ∧ #(exceptional c t) ≤ a := by
  have ha : a+d < Fintype.card F := by have k := h.short; omega
  obtain ⟨U,H,u,i,j,f,l,x,y⟩ := multiplied r c hr hc ha h.tall e
  obtain ⟨G,P,J,g,p,k,rfl,rfl⟩ := split U H u
  have w := width_le g p i f
  have v := height_le g p j l
  obtain ⟨wx,wy⟩ := two_axes g p k hr hc x y w v h
  obtain ⟨z,t,rfl⟩ := constant p (width_zero wx).1 (height_zero wy).1
  rw [map_mul,map_mul,swap_C_C] at y
  refine ⟨quotient J z,quotient (swap J) z,quotient_degree (width_zero wx).2 _,
    quotient_degree ((dx_swap _).le.trans (height_zero wy).2) _,compatible _ _,?_,?_⟩
  · exact (except_le t x g).trans (by omega)
  · exact (except_le t y (swapped g)).trans (show dx G ≤ a by omega)

end MIPStar.GapFormal.ScalePrice.Plane
