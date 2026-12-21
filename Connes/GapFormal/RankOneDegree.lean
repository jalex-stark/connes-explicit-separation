import Connes.GapFormal.SourceResult
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Dinur/paper/costdirections.tex eq:capacity and costterminal.tex.
Count admissible exponent vectors by fixing the first exponent. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Codes
open Wire SumTest Curve Finset Module
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F]

namespace Adjacent

section

/-- Bound the first exponent by m and every adjacent sum by fourteen. -/
def fits {n : ℕ} (m : ℕ) (a : Fin n → Fin 15) :=
  (∀ i : Fin n, i.val = 0 → (a i).val ≤ m) ∧
    ∀ i j, i.val+1 = j.val → (a i).val+(a j).val ≤ 14

/-- Exponent words satisfying the initial and adjacency bounds. -/
abbrev Words (n m : ℕ) := {a : Fin n → Fin 15 // fits m a}
/-- Number of admissible exponent words of length n. -/
def size (n m : ℕ) := Fintype.card (Words n m)

variable {n m : ℕ}
/-- Peel off the first exponent and update the bound on the tail. -/
lemma cut (a : Fin (n+1) → Fin 15) : fits m a ↔
    (a 0).val ≤ m ∧ fits (14-(a 0).val) (Fin.tail a) := by
  constructor
  · rintro ⟨h,k⟩
    refine ⟨h 0 rfl,?_,fun i j e => k i.succ j.succ (by simp [e])⟩
    intro i hi
    have h' := k 0 i.succ (by simp [hi])
    unfold Fin.tail
    omega
  · rintro ⟨h,r,k⟩
    refine ⟨fun i e => by rw [show i = 0 from Fin.ext e]; exact h,?_⟩
    intro i j
    refine Fin.cases ?_ (fun l => ?_) j
    · simp
    refine Fin.cases ?_ (fun t => ?_) i
    · intro e
      have ht := r l (by simpa using e.symm)
      unfold Fin.tail at ht
      omega
    · intro e
      exact k t l (by simpa using e)

/-- Bijection from nonempty words to an initial exponent and its admissible tail. -/
def uncons (h : m ≤ 14) : Words (n+1) m ≃ Σ i : Fin (m+1), Words n (14-i.val) where
  toFun a :=
    let t := (cut a.val).mp a.property
    ⟨⟨_,Nat.lt_succ_of_le t.1⟩,Fin.tail a.val,t.2⟩
  invFun b :=
    let x : Fin 15 := ⟨b.1.val,by omega⟩
    ⟨Fin.cons x b.2.val,(cut _).mpr (by
      simp only [Fin.cons_zero,Fin.tail_cons]
      exact ⟨Nat.le_of_lt_succ b.1.isLt,b.2.property⟩)⟩
  left_inv a := Subtype.ext (Fin.cons_self_tail a.val)
  right_inv b := by
    rcases b with ⟨i,v⟩
    refine Sigma.ext rfl ?_
    refine heq_of_eq (Subtype.ext ?_)
    funext j
    dsimp only [Fin.tail]
    rw [Fin.cons_succ]

/-- Count admissible words by summing tail counts over the first exponent. -/
lemma step (n : ℕ) (h : m ≤ 14) :
    size (n+1) m = ∑ i ∈ range (m+1), size n (14-i) := by
  rw [size,Fintype.card_congr (uncons h),Fintype.card_sigma]
  exact Fin.sum_univ_eq_sum_range (fun i => size n (14-i)) _

/-- For every initial bound there is a unique empty word. -/
lemma initial (m : ℕ) : size 0 m = 1 := by
  have : Nonempty (Words 0 m) :=
    ⟨⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩⟩
  exact Fintype.card_eq_one_iff.mpr ⟨Classical.arbitrary _,fun _ => Subsingleton.elim _ _⟩

end

/-! Dinur/paper/costdirections.tex eq:capacity. Integer certificate
for the prefix sum recursion in costterminal.tex with n=18, d=14.
Each row is checked by the kernel against the preceding one. -/

/-- Read a proposed count from the finite row, using zero outside it. -/
def value (v : List ℕ) (i : ℕ) := v[i]?.getD 0
/-- Certificate for every possible initial bound at the given length. -/
def Row (n : ℕ) (v : List ℕ) := ∀ i : Fin 15, size n i.val = value v i.val

/-- Verify the next table row by the prefix-sum recurrence. -/
lemma advance {n : ℕ} {u v : List ℕ} (h : Row n u)
    (k : ∀ i : Fin 15, value v i.val =
      (if i.val = 0 then 0 else value v (i.val-1))+value u (14-i.val)) :
    Row (n+1) v := by
  intro m
  have o (j : ℕ) (hj : j ≤ 14) : size n j = value u j := h ⟨j,by omega⟩
  suffices ∀ j : ℕ, j ≤ 14 → size (n+1) j = value v j from this m.val (by omega)
  intro j hj
  have t := k ⟨j,by omega⟩
  dsimp only at t
  induction j with
  | zero => simpa [step n hj,t] using o 14 le_rfl
  | succ j ih =>
    have hj' : j ≤ 14 := by omega
    specialize ih hj' (k ⟨j,by omega⟩)
    rw [step n hj'] at ih
    rw [step n hj,sum_range_succ,ih,t,if_neg (Nat.succ_ne_zero _),Nat.add_sub_cancel,
      o _ (by omega)]

/-- Proposed vector of prefix counts at depth 0. -/
private def v0 : List ℕ :=
  [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]

/-- Proposed vector of prefix counts at depth 1. -/
private def v1 : List ℕ :=
  [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

/-- Proposed vector of prefix counts at depth 2. -/
private def v2 : List ℕ :=
  [15,29,42,54,65,75,84,92,99,105,110,114,117,119,120]

/-- Proposed vector of prefix counts at depth 3. -/
private def v3 : List ℕ :=
  [120,239,356,470,580,685,784,876,960,1035,1100,1154,1196,1225,1240]

/-- Proposed vector of prefix counts at depth 4. -/
private def v4 : List ℕ :=
  [1240,2465,3661,4815,5915,6950,7910,8786,9570,10255,10835,11305,11661,11900,12020]

/-- Proposed vector of prefix counts at depth 5. -/
private def v5 : List ℕ :=
  [12020,23920,35581,46886,57721,67976,77546,86332,94242,101192,107107,111922,115583,118048,
   119288]

/-- Proposed vector of prefix counts at depth 6. -/
private def v6 : List ℕ :=
  [119288,237336,352919,464841,571948,673140,767382,853714,931260,999236,1056957,1103843,
   1139424,1163344,1175364]

/-- Proposed vector of prefix counts at depth 7. -/
private def v7 : List ℕ :=
  [1175364,2338708,3478132,4581975,5638932,6638168,7569428,8423142,9190524,9863664,10435612,
   10900453,11253372,11490708,11609996]

/-- Proposed vector of prefix counts at depth 8. -/
private def v8 : List ℕ :=
  [11609996,23100704,34354076,45254529,55690141,65553805,74744329,83167471,90736899,97375067,
   103013999,107595974,111074106,113412814,114588178]

/-- Proposed vector of prefix counts at depth 9. -/
private def v9 : List ℕ :=
  [114588178,228000992,339075098,446671072,549685071,647060138,737797037,820964508,895708837,
   961262642,1016952783,1062207312,1096561388,1119662092,1131272088]

/-- Proposed vector of prefix counts at depth 10. -/
private def v10 : List ℕ :=
  [1131272088,2250934180,3347495568,4409702880,5426655663,6387918305,7283627142,8104591650,
   8842388687,9489448825,10039133896,10485804968,10824880066,11052881058,11167469236]

/-- Proposed vector of prefix counts at depth 11. -/
private def v11 : List ℕ :=
  [11167469236,22220350294,33045230360,43531035328,53570169224,63059618049,71902006736,
   80006598386,87290225528,93678143833,99104799496,103514502376,106861997944,109112932124,
   110244204212]

/-- Proposed vector of prefix counts at depth 12. -/
private def v12 : List ℕ :=
  [110244204212,219357136336,326219134280,429733636656,528838436152,622516579985,709806805513,
   789813403899,861715410635,924775028684,978345197908,1021876233236,1054921463596,
   1077141813890,1088309283126]

/-- Proposed vector of prefix counts at depth 13. -/
private def v13 : List ℕ :=
  [1088309283126,2165451097016,3220372560612,4242248793848,5220593991756,6145369020440,
   7007084431075,7796897834974,8506704640487,9129221220472,9658059656624,10087793293280,
   10414012427560,10633369563896,10743613768108]

/-- Proposed vector of prefix counts at depth 14. -/
private def v14 : List ℕ :=
  [10743613768108,21376983332004,31790995759564,41878789052844,51536848709468,60666069929940,
   69172774570427,76969672405401,83976756836476,90122125856916,95342719848672,99584968642520,
   102805341203132,104970792300148,106059101583274]

/-- Proposed vector of prefix counts at depth 15. -/
private def v15 : List ℕ :=
  [106059101583274,211029893883422,313835235086554,413420203729074,508762923577746,
   598885049434662,682861806271138,759831478676539,829004253246966,889670323176906,
   941207171886374,983085960939218,1014876956698782,1036253940030786,1046997553798894]

/-- Proposed vector of prefix counts at depth 16. -/
private def v16 : List ℕ :=
  [1046997553798894,2083251493829680,3098128450528462,4081214411467680,5022421583354054,
   5912091906530960,6741096159777926,7500927638454465,8183789444725603,8782674494160265,
   9291437417738011,9704857621467085,10018692856553639,10229722750437061,10335781852020335]

/-- Proposed vector of prefix counts at depth 17. -/
private def v17 : List ℕ :=
  [10335781852020335,20565504602457396,30584197459011035,40289055080478120,49580492498216131,
   58363166992376396,66546956437101999,74047884075556464,80788980235334390,86701072141865350,
   91723493725219404,95804708136687084,98902836587215546,100986088081045226,102033085634844120]

/-- Proposed vector of prefix counts at depth 18. -/
private def v18 : List ℕ :=
  [102033085634844120,203019173715889346,301922010303104892,397726718439791976,
   489450212165011380,576151284306876730,656940264542211120,730988148617767584,
   797535105054869583,855898272047245979,905478764545462110,945767819625940230,
   976352017084951265,996917521687408661,1007253303539428996]

/-- The first vector gives the initial prefix counts. -/
private lemma row0 : Row 0 v0 := by
  intro i
  rw [initial]
  revert i
  decide +kernel

/-- Verify the prefix recurrence at depth 1. -/
private lemma row1 : Row 1 v1 :=
  advance row0 (by decide +kernel)

/-- Verify the prefix recurrence at depth 2. -/
private lemma row2 : Row 2 v2 :=
  advance row1 (by decide +kernel)

/-- Verify the prefix recurrence at depth 3. -/
private lemma row3 : Row 3 v3 :=
  advance row2 (by decide +kernel)

/-- Verify the prefix recurrence at depth 4. -/
private lemma row4 : Row 4 v4 :=
  advance row3 (by decide +kernel)

/-- Verify the prefix recurrence at depth 5. -/
private lemma row5 : Row 5 v5 :=
  advance row4 (by decide +kernel)

/-- Verify the prefix recurrence at depth 6. -/
private lemma row6 : Row 6 v6 :=
  advance row5 (by decide +kernel)

/-- Verify the prefix recurrence at depth 7. -/
private lemma row7 : Row 7 v7 :=
  advance row6 (by decide +kernel)

/-- Verify the prefix recurrence at depth 8. -/
private lemma row8 : Row 8 v8 :=
  advance row7 (by decide +kernel)

/-- Verify the prefix recurrence at depth 9. -/
private lemma row9 : Row 9 v9 :=
  advance row8 (by decide +kernel)

/-- Verify the prefix recurrence at depth 10. -/
private lemma row10 : Row 10 v10 :=
  advance row9 (by decide +kernel)

/-- Verify the prefix recurrence at depth 11. -/
private lemma row11 : Row 11 v11 :=
  advance row10 (by decide +kernel)

/-- Verify the prefix recurrence at depth 12. -/
private lemma row12 : Row 12 v12 :=
  advance row11 (by decide +kernel)

/-- Verify the prefix recurrence at depth 13. -/
private lemma row13 : Row 13 v13 :=
  advance row12 (by decide +kernel)

/-- Verify the prefix recurrence at depth 14. -/
private lemma row14 : Row 14 v14 :=
  advance row13 (by decide +kernel)

/-- Verify the prefix recurrence at depth 15. -/
private lemma row15 : Row 15 v15 :=
  advance row14 (by decide +kernel)

/-- Verify the prefix recurrence at depth 16. -/
private lemma row16 : Row 16 v16 :=
  advance row15 (by decide +kernel)

/-- Verify the prefix recurrence at depth 17. -/
private lemma row17 : Row 17 v17 :=
  advance row16 (by decide +kernel)

/-- Verify the prefix recurrence at depth 18. -/
private lemma row18 : Row 18 v18 :=
  advance row17 (by decide +kernel)

/-- Exact cardinality of the length-eighteen exponent set. -/
theorem count : Fintype.card (Words 18 14) = 1007253303539428996 :=
  (row18 14).trans (by decide)

/-! Use the first colors
at even indices and the last ones at odd indices. This fixed choice
partitions each admissible vector into fourteen nonadjacent sets. -/

/-- Allowed exponent vector for an eighteen-variable label. -/
abbrev Exponent := Words 18 14

/-- Reverse the order of the fourteen layer indices at odd positions. -/
def rank (i : Fin 18) (k : Fin 14) : ℕ :=
  if i.val % 2 = 0 then k.val else 13-k.val

/-- Positions using the selected factor in the decomposition of an exponent. -/
def layer (a : Exponent) (k : Fin 14) := univ.filter fun i => rank i k < (a.val i).val

/-- No two consecutive indices occur in the selected set. -/
def Sparse (S : Finset (Fin 18)) := ∀ i ∈ S, ∀ j ∈ S, i.val+1 ≠ j.val

/-- Alternating from opposite ends prevents adjacent entries in a layer. -/
lemma sparse (a : Exponent) (k) : Sparse (layer a k) := by
  intro i hi j hj h
  have e := a.property.2 i j h
  have x := (mem_filter.mp hi).2
  have y := (mem_filter.mp hj).2
  unfold rank at x y
  split at x <;> split at y <;> omega

/-- Each coordinate appears in exactly as many layers as its exponent. -/
lemma amount (a : Exponent) (i) : #{k : Fin 14 | i ∈ layer a k} = (a.val i).val := by
  conv_rhs => rw [← card_range (a.val i).val]
  apply card_bij (fun k _ => rank i k)
  · intro k h
    exact mem_range.mpr (mem_filter.mp (mem_filter.mp h).2).2
  · intro k _ l _ e
    unfold rank at e
    split at e <;> omega
  · intro j hj
    have h := mem_range.mp hj
    let k : Fin 14 := ⟨if i.val%2 = 0 then j else 13-j,by split <;> omega⟩
    have e : rank i k = j := by unfold rank k; split <;> simp_all; omega
    exact ⟨k,mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,e ▸ h⟩⟩,e⟩

/-- Group the layer products to recover the original monomial. -/
theorem product (a : Exponent) (x : Point F) :
    (∏ k, ∏ i ∈ layer a k, x i) = ∏ i, x i^(a.val i).val := by
  have e (k) : (∏ i ∈ layer a k, x i) = ∏ i, if i ∈ layer a k then x i else 1 := by
    rw [← prod_filter,filter_mem_eq_inter,univ_inter]
  simp_rw [e]
  rw [prod_comm]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_filter,prod_const,amount]

/-- Regroup the squared-index weights by coordinate. -/
theorem weight (a : Exponent) :
    (∑ k, ∑ i ∈ layer a k, i.val^2) = ∑ i, (a.val i).val*i.val^2 := by
  have e (k) : (∑ i ∈ layer a k, i.val^2) = ∑ i, if i ∈ layer a k then i.val^2 else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  simp_rw [e]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter,sum_const,smul_eq_mul,amount]

end Adjacent

/-! Dinur/paper/costdirections.tex, shifted Hankel minors. Rows
and columns are zero based, with entry index r + l(j) - j (sec:directions). -/
section
open Adjacent

namespace Block

variable {n : ℕ} (l : Fin n ↪o Fin 18)

/-- Neighboring values cannot both occur in the index list. -/
def Separated := ∀ i j, (l i).val+1 ≠ (l j).val

/-- The increasing enumeration of a sparse set is separated. -/
theorem of_sparse {S : Finset (Fin 18)} (h : Sparse S) :
    Separated (S.orderEmbOfFin rfl) := fun i j =>
  h _ (S.orderEmbOfFin_mem _ i) _ (S.orderEmbOfFin_mem _ j)

/-- The j-th selected index is at least j. -/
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

/-- Column offset obtained by subtracting the column position from its selected index. -/
def shift (j : Fin n) := (l j).val-j.val

/-- Nonadjacency makes the column offsets strictly increasing. -/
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

/-- On the diagonal the shifted index is the original selected coordinate. -/
lemma diag (i : Fin n) : i.val + shift l i = (l i).val :=
  Nat.add_sub_of_le (base l i)

variable (h : Separated l)
include h
/-- Every shifted row and column index lies below eighteen. -/
lemma index_lt (i j : Fin n) : i.val+shift l j < 18 := by
  rcases le_total i j with t|t
  · exact lt_of_le_of_lt (Nat.add_le_add_right (Fin.le_def.mp t) _)
      ((diag l j).trans_lt (l j).isLt)
  · exact lt_of_le_of_lt (Nat.add_le_add_left ((increasing l h).monotone t) _)
      ((diag l i).trans_lt (l i).isLt)

/-- Point coordinate used at one entry of the shifted Hankel matrix. -/
def index (i j : Fin n) : Fin 18 := ⟨_,index_lt l h i j⟩

/-- The diagonal index is the selected coordinate. -/
lemma diagonal (i : Fin n) : index l h i i = l i := Fin.ext (diag l i)

/-- Shifted Hankel submatrix of the point coordinates. -/
def minor (x : Point F) : Matrix (Fin n) (Fin n) F := Matrix.of fun i j => x (index l h i j)

end Block
end

/-! Dinur/paper/costdirections.tex. A bordered matrix transfers the
rank-one perturbation to a single row. No nonsingularity premise is
needed, even at the constant part of the polynomial. -/
namespace Block
open Matrix Polynomial
open scoped Polynomial

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Every affine function has degree at most one (sec:directions). -/
lemma affine (a b : F) : Degree 1 (fun t => a + t*b) := by
  have h : Degree 1 (fun t : F => t) := ⟨X,by simp,fun _ => eval_X⟩
  exact (Degree.const 1 a).add (h.mul (Degree.const 0 b))

/-- The determinant under a rank-one perturbation is affine even at a singular matrix
(sec:directions). -/
theorem rank_one (A : Matrix I I F) (u v : I → F) :
    Degree 1 (fun t => (A+t • vecMulVec u v).det) := by
  let U := replicateCol Unit u
  let V := replicateRow Unit v
  let B := fromBlocks A U (0 : Matrix Unit I F) (1 : Matrix Unit Unit F)
  let w : I ⊕ Unit → F := Sum.elim (fun i => -v i) (fun _ => 0)
  let k : I ⊕ Unit := .inr ()
  have e (t : F) : B.updateRow k (B k+t • w) = fromBlocks A U ((-t) • V) 1 := by
    ext i j
    cases i <;> cases j <;> simp [B,k,updateRow_apply,w,V]
  have q (t : F) : (A+t • vecMulVec u v).det = B.det+t*(B.updateRow k w).det := by
    have m : U * ((-t) • V) = -(t • vecMulVec u v) := by
      ext i j
      simp [U,V,mul_apply,vecMulVec]
      ring
    have z := congrArg det (e t)
    rw [det_fromBlocks_one₂₂,m,sub_neg_eq_add,det_updateRow_add,updateRow_eq_self,
      det_updateRow_smul] at z
    exact z.symm
  simp only [q]
  exact affine ..

end Block

end MIPStar.GapFormal.ScalePrice.Codes
