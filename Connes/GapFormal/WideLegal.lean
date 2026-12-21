import Connes.GapFormal.WidePairs

/-! costlines.tex. Scalar second moment including repeated parameters (sec:planes). -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Wide
open Signal (Draw)
open Wire Grove.Decode Finset SumTest
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {F A I : Type} [Field F] [Fintype F]
local notation "Par" => (Draw.uniform F)
local notation "δ₀" => Grove.Decode.miss
local notation "Pts" => (Draw.uniform (V F))
local notation "Lns" => (Draw.uniform (V F × V F))
local notation "Dirs" => (Draw.uniform (V F × F))

section
variable (q : Fintype.card F = 2^18)

include q in
/-- A repeated parameter has mass one over the field size. -/
lemma diagonal (i : F) (x : ℝ) :
    (Par).E (fun j => if i = j then x else 0) = 1/262144*x := by
  simp only [Draw.uniform,Draw.E,← Finset.mul_sum,sum_ite_eq,mem_univ,if_true]
  rw [q]
  norm_num

variable (f : V F → ℝ)

/-- Compute the centered product at two parameters on the same line. -/
lemma products (i j : F) :
    (Lns).E (fun w => f (run w i) * f (run w j)) =
    ((Pts).E f)^2 + if i = j then Moving.variance (Pts) f else 0 := by
  by_cases a : i = j
  · rw [if_pos a,a]
    simp only [← sq,single j (fun x => (f x)^2),Moving.variance]
    ring
  rw [if_neg a,add_zero,pair a (fun x y => f x * f y)]
  simp only [Draw.scale,Draw.scale',sq]

include q in
/-- The variance of a random line mean is divided by the field size. -/
lemma along_second :
    (Lns).E (fun w => ((Par).E fun i => f (run w i))^2) =
    ((Pts).E f)^2 + 1/262144 * Moving.variance (Pts) f := by
  have h (w : V F × V F) : ((Par).E fun i => f (run w i))^2 =
      (Par).E (fun i => (Par).E fun j => f (run w i) * f (run w j)) := by
    simp only [Draw.scale,Draw.scale',sq]
  simp_rw [h]
  rw [Draw.flip]
  refine Eq.trans (Draw.cong _ (g := fun _ => ((Pts).E f)^2 +
    1/262144 * Moving.variance (Pts) f) ?_) (Draw.const ..)
  intro i
  rw [Draw.flip]
  simp only [products,Draw.add,Draw.const,diagonal q]

include q in
/-- Transfer the line variance bound to the uniform direction average. -/
lemma full : (Pts).E (lineVar f) = 1/262144 * Moving.variance (Pts) f := by
  have k := along_second q f
  rw [uniform_prod,Draw.flip] at k
  change (Pts).E (fun s => (Pts).E fun x => (along f s x)^2) = _ at k
  unfold lineVar
  simp only [sub_sq,Draw.add,Draw.sub,Draw.scale',Draw.scale,along_E,Draw.const,k]
  ring

end

/-! costdirections.tex. Cost of restricting the distribution of directions (sec:directions). -/
section
open Correction (avg_eq exists_le_avg avg_univ avg_zero trim trim_size
  trim_mean trim_sub trim_le real_size ordered)
local notation "R" => (Fintype.card (V F) : ℝ)

/-- A set of directions of positive density is nonempty. -/
lemma dense {S : Finset (V F)} {b : ℝ} (p : 0 < b) (a : b*R ≤ #S) :
    S.Nonempty := by
  have k : 0 < (#S:ℝ) := lt_of_lt_of_le (by positivity) a
  exact card_pos.mp (by exact_mod_cast k)

/-- Pass from the restricted average to the full average paying for density. -/
lemma restrict {S : Finset (V F)} {b : ℝ} (s : S.Nonempty) (k : b*R ≤ #S)
    (g : V F → ℝ) (a : ∀ i, 0 ≤ g i) : b*Correction.avg S g ≤ (Pts).E g := by
  apply le_of_mul_le_mul_left _ (show 0 < R by positivity)
  rw [← mul_assoc,mul_comm _ b,← avg_univ,← card_univ (α:=V F),Correction.avg_sum univ_nonempty]
  refine (mul_le_mul_of_nonneg_right k (Correction.avg_nn S a)).trans ?_
  rw [Correction.avg_sum s]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => a i)

variable (f : FunctionOn F) (S : Finset (V F))

/-- Mean raw error on a subset of directions. -/
def error := Correction.avg S (err f)
/-- Expected remaining error after a correction in the subset. -/
def after := Correction.avg S (fun i => error (improve f i) S)

/-- The restricted mean error is nonnegative. -/
lemma error_nn : 0 ≤ error f S := Correction.avg_nn S (err_nn f)

/-- Choose a correction with remaining error no larger than its average. -/
lemma choose_first (s : S.Nonempty) : ∃ i ∈ S, error (improve f i) S ≤ after f S :=
  exists_le_avg s _

/-- Choose a correction controlling both movement and subsequent error. -/
lemma choose_next (s : S.Nonempty) :
    ∃ i ∈ S, err f i + 15*error (improve f i) S ≤ error f S + 15*after f S := by
  have k := exists_le_avg s (fun i => err f i + 15*error (improve f i) S)
  have j : Correction.avg S (fun i => err f i + 15*error (improve f i) S) =
      error f S + 15*after f S := by
    unfold after error Correction.avg
    simp only [sum_add_distrib,← Finset.mul_sum]
    ring
  rwa [j] at k

/-- The expected remaining error is nonnegative. -/
lemma after_nn : 0 ≤ after f S := Correction.avg_nn S (fun i => error_nn (improve f i) S)

/-- Obtain contraction after restricting the direction law to a dense subset. -/
theorem contract (q : Fintype.card F = 2^18) {b t : ℝ} (pos : 0 < b) (k : b*R ≤ #S)
    (p : 0 ≤ t) (h : ∀ i ∈ S, err f i ≤ Two.cutoff-t) :
    after f S * (b*262144*t^2) ≤ error f S*(1-error f S) := by
  have s := dense pos k
  letI : Nonempty S := s.to_subtype
  let D := Draw.uniform S
  have n : after f S*t^2 ≤ D.E (fun i => Correction.avg S (lineVar (lossAt f i.val))) := by
    simp only [after,error,avg_eq]
    exact ordered D (fun i j => err (improve f i.val) j.val)
      (fun i j => lineVar (lossAt f i.val) j.val) (t^2)
      (fun i j => pair_bound q f _ _ p (h _ i.prop) (h _ j.prop))
  have m := D.mono fun i => restrict s k (lineVar (lossAt f i.val))
    (fun _ => (Pts).nn fun _ => sq_nonneg _)
  simp only [full q,err_var,Draw.scale] at m
  have a := (mul_le_mul_of_nonneg_left n pos.le).trans m
  have y := sub_nonneg.mp (variance_pos D (fun i => err f i.val))
  have u : error f S = D.E (fun i => err f i.val) := avg_eq _ _
  simp only [show ∀ x : ℝ, x*(1-x) = x-x^2 by intro x; ring,Draw.sub] at a
  rw [u]
  linarith only [a,y]

end

/-! One fixed truncation suffices for the raw line distribution (sec:directions). -/
section
open Correction (avg_nn avg_sum avg_eq exists_le_avg avg_univ avg_zero trim trim_size
  trim_mean trim_sub trim_le real_size ordered)
local notation "R" => (Fintype.card (V F) : ℝ)
open Correction (reserve reserve_start reserve_next)

variable (f g h : FunctionOn F)

/-- Uniform discrepancy of two raw point functions. -/
def distance := apart (Pts) f g

/-- The discrepancy is nonnegative. -/
lemma distance_nn : 0 ≤ distance f g := (Pts).nn fun _ => miss_nn _ _

/-- The discrepancy satisfies the triangle inequality. -/
lemma distance_tri : distance f h ≤ distance f g + distance g h := by
  unfold distance apart
  rw [← Draw.add]
  exact (Pts).mono fun _ => miss_tri _ _ _

/-- Bound the distance after a correction by its error and the earlier distance. -/
lemma moving (s : V F) : distance f (improve g s) ≤ distance f g + err g s :=
  distance_tri f g (improve g s)

/-- The reserve retains at least 1.3 percent of directions. -/
lemma reserved {K e : ℝ} (k : 4/100*R ≤ K) (p : 0 ≤ e) : 13/1000*R ≤ reserve K e := by
  unfold reserve
  have a : 0 ≤ R := by positivity
  linarith only [a,k,mul_nonneg (show 0 ≤ K by linarith only [a,k]) p]

/-- Choose the initial direction subset and correction from the average error bound. -/
theorem first_move (q : Fintype.card F = 2^18)
    (h : (Pts).E (err f) < 172/1000) :
    ∃ (S : Finset (V F)) (s : V F), 4/100*R ≤ #S ∧ err f s ≤ Two.cutoff ∧
      error (improve f s) S ≤ 373/10000 := by
  let T := trim univ (err f) (18/100)
  have k := trim_size (z:=18/100) univ_nonempty (err_nn f)
  rw [card_univ,avg_univ] at k
  have a : 0 ≤ R := by positivity
  have l : 4/100*R ≤ #T := by
    unfold T
    linarith only [k,a,mul_le_mul_of_nonneg_left h.le a]
  have n := dense (by norm_num : (0:ℝ) < 4/100) l
  have e : error f T ≤ (Pts).E (err f) := by rw [← avg_univ]; exact trim_mean n
  have w (i) (hi : i ∈ T) : err f i ≤ Two.cutoff-26/1000 := by
    rw [show Two.cutoff-26/1000 = 18/100 by norm_num [Two.cutoff]]
    exact trim_le hi
  have j := contract f T q (by norm_num) l (by norm_num) w
  obtain ⟨s,hs,d⟩ := choose_first f T n
  refine ⟨T,s,l,(w s hs).trans (sub_le_self _ (by norm_num)),?_⟩
  linarith only [sq_nonneg (error f T),e,h,j,d]

end

/-! Stop at a minimum over a finite set of pairs (sec:directions). -/
section
open Correction (avg_eq exists_le_avg avg_univ avg_zero trim trim_size
  trim_mean trim_sub trim_le real_size ordered)
local notation "R" => (Fintype.card (V F) : ℝ)
open Correction (reserve reserve_start reserve_next)

/-- Keep K fixed at the starting size while trimming and correcting. -/
structure Stable (f : FunctionOn F) (K : ℝ) (g : FunctionOn F) (S : Finset (V F)) : Prop where
  initial : 4/100*R ≤ K
  bound : (#S:ℝ) ≤ K
  kept : reserve K (error g S) ≤ (#S:ℝ)
  moved : distance f g + 6*error g S ≤ 1/2

variable {f g : FunctionOn F} {K : ℝ} {S : Finset (V F)}

/-- The stable subset retains the required positive density. -/
lemma Stable.count (h : Stable f K g S) : 13/1000*R ≤ #S := by
  exact (reserved h.initial (error_nn g S)).trans h.kept

/-- Every stable direction set is nonempty. -/
lemma Stable.nonempty (h : Stable f K g S) : S.Nonempty := by
  exact dense (by norm_num) h.count

/-- The new reserve fits in the subset after trimming. -/
lemma Stable.trimmed (h : Stable f K g S) :
    reserve K (2/5*error g S) ≤ (#(trim S (err g) (1/10)):ℝ) :=
  reserve_next h.kept h.bound (error_nn _ _) (trim_size h.nonempty (err_nn g))

/-- Initialize the stable approximation with the first correction. -/
lemma Stable.start (q : Fintype.card F = 2^18) (h : (Pts).E (err f) < 172/1000) :
    ∃ (K : ℝ) (g : FunctionOn F) (S : Finset (V F)), Stable f K g S := by
  obtain ⟨T,s,n,i,k⟩ := first_move f q h
  refine ⟨#T,improve f s,T,n,le_rfl,reserve_start (by positivity) k,?_⟩
  change err f s + 6*error (improve f s) T ≤ 1/2
  unfold Two.cutoff at i
  linarith only [i,k]

/-- Reduce remaining error by a factor of two fifths preserving stability. -/
theorem Stable.update (q : Fintype.card F = 2^18) (h : Stable f K g S) :
    ∃ (u : FunctionOn F) (T : Finset (V F)), Stable f K u T ∧
      error u T ≤ 2/5*error g S := by
  let T := trim S (err g) (1/10)
  have c : 13/1000*R ≤ (#T:ℝ) := (reserved h.initial (mul_nonneg (by norm_num)
    (error_nn _ _))).trans h.trimmed
  have n := dense (by norm_num) c
  have i : error g T ≤ error g S := trim_mean n
  have p : 0 ≤ Two.cutoff-1/10 := by norm_num [Two.cutoff]
  have m := contract g T q (by norm_num) c p (fun j hj => by
    rw [sub_sub_cancel]; exact trim_le hj)
  have b : after g T ≤ 1/30*error g T := by
    unfold Two.cutoff at m
    linarith only [m,sq_nonneg (error g T),after_nn g T]
  obtain ⟨s,_,w⟩ := choose_next g T n
  have r : error (improve g s) T ≤ 2/5*error g S := by
    linarith only [err_nn g s,w,b,i,error_nn g T]
  refine ⟨improve g s,T,⟨h.initial,?_,?_,?_⟩,r⟩
  · have z : #T ≤ #S := card_le_card trim_sub
    exact le_trans (by exact_mod_cast z : (#T:ℝ) ≤ #S) h.bound
  · refine le_trans ?_ h.trimmed
    apply mul_le_mul_of_nonneg_left _ (by exact le_trans (by positivity) h.initial)
    linarith only [r]
  · linarith only [moving f g s,h.moved,w,b,i,error_nn g T,error_nn (improve g s) T]

variable (f : FunctionOn F)

/-- A stable approximation of minimum error has zero error on the selected directions. -/
theorem minimum (q : Fintype.card F = 2^18) (h : (Pts).E (err f) < 172/1000) :
    ∃ (g : FunctionOn F) (S : Finset (V F)),
      13/1000*R ≤ #S ∧ distance f g ≤ 1/2 ∧ error g S = 0 := by
  obtain ⟨K,g,S,z⟩ := Stable.start q h
  let U := univ.filter fun a : FunctionOn F × Finset (V F) => Stable f K a.1 a.2
  have p : U.Nonempty := ⟨(g,S),mem_filter.mpr ⟨mem_univ _,z⟩⟩
  obtain ⟨⟨u,T⟩,i,j⟩ := exists_min_image U (fun a => error a.1 a.2) p
  have k : Stable f K u T := (mem_filter.mp i).2
  obtain ⟨v,B,w,t⟩ := Stable.update q k
  have y : error u T ≤ error v B := j (v,B) (mem_filter.mpr ⟨mem_univ _,w⟩)
  exact ⟨u,T,k.count,by linarith only [k.moved,error_nn u T],
    by linarith only [error_nn u T,y,t]⟩

end

/-! A dense pencil through an arbitrary raw direction (sec:directions). -/
open Correction (avg_nn avg_sum avg_eq exists_le_avg avg_univ avg_zero trim trim_size
  trim_mean trim_sub trim_le real_size ordered)
local notation "R" => (Fintype.card (V F) : ℝ)

section

/-- Parameterize directions on a pencil at a fixed nonzero parameter. -/
def turn (d : V F) {a : F} (k : a ≠ 0) : V F ≃ V F where
  toFun x := shift d x a
  invFun y := a⁻¹ • (y-d)
  left_inv x := by simp only [shift,add_sub_cancel_left,inv_smul_smul₀ k]
  right_inv y := by simp only [shift,smul_inv_smul₀ k,add_sub_cancel]

variable (S : Finset (V F)) (d : V F)

/-- Parameters of the pencil that fall in the retained set. -/
def hits (x : V F) : Finset F := univ.filter fun a => shift d x a ∈ S

/-- Bound the probability of landing in the retained directions allowing for zero. -/
lemma chance (h : 13/1000*R ≤ #S) (a : F) :
    13/1000 - (if a = 0 then 13/1000 else 0) ≤
    (Pts).E (fun x => if shift d x a ∈ S then 1 else 0) := by
  by_cases k : a = 0
  · rw [if_pos k,sub_self]
    exact (Pts).nn fun _ => by split <;> norm_num
  rw [if_neg k,sub_zero]
  refine le_trans ?_ (uniform_equiv (turn d k) (fun y => if y ∈ S then 1 else 0)).ge
  rw [← avg_univ,Correction.avg,card_univ,← sum_filter,filter_mem_eq_inter,
    univ_inter,sum_const,nsmul_eq_mul,mul_one]
  exact (le_div_iff₀ (by positivity)).mpr h

/-- Choose a pencil through a given direction with more than 918 good parameters. -/
theorem pencil (q : Fintype.card F = 2^18) (h : 13/1000*R ≤ #S) :
    ∃ x, 918 < #(hits S d x) := by
  by_contra! l
  have k := sum_le_sum (s:=univ) (fun a _ => chance S d h a)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,q,sum_ite_eq',if_pos (mem_univ _),
    ← Draw.sum] at k
  have j : (Pts).E (fun x => ∑ a : F, if shift d x a ∈ S then (1:ℝ) else 0) ≤ 918 := by
    refine le_trans ((Pts).mono (g:=fun _ => (918:ℝ)) fun x => ?_) (Draw.const ..).le
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    change (#(hits S d x):ℝ) ≤ 918
    exact_mod_cast l x
  norm_num at k j
  linarith only [k,j]

end

/-! Restore every direction by two applications of interpolation (sec:directions). -/
section

/-- Require degree at most 459 on each translate of a direction. -/
def good (f : FunctionOn F) (d : V F) :=
  ∀ y : V F, Degree 459 (fun t : F => f (shift y d t))

/-- Only restrictions to affine lines will be queried, including coordinate lines. -/
def Legal (f : FunctionOn F) := ∀ d, good f d
/-- Functions satisfying the raw degree constraint on every line. -/
abbrev Label (F : Type) [Field F] := { f : FunctionOn F // Legal f }

variable (q : Fintype.card F = 2^18) (f : FunctionOn F)

omit [Fintype F] in
/-- Multiplication by a field constant has degree at most one. -/
lemma linear (a : F) : Degree 1 (fun x => x*a) :=
  Degree.identity.mul (Degree.const 0 _)

include q in
/-- The difference of two good directions gives a degree 918 path. -/
lemma diff_path {u v : V F} (h : good f u) (k : good f v) (z : V F) (a : F) :
    Degree 918 (fun r : F => f (z+(r*a) • (v-u))) := by
  obtain ⟨E⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (459+1)) ≤ Fintype.card F by rw [Fintype.card_fin,q]; norm_num)
  let w (r b : F) := f (shift (shift z v (r*a)) u b)
  have J (b : F) : Degree 459 (fun r => w r b) := by
    simp only [w,other z v]
    exact (k (shift z u b)).compose (linear a)
  have Q := Degree.step E w _ (fun r => h (shift z v (r*a))) (linear (-a)) J
  simpa only [w,shift,mul_neg,neg_smul,smul_add,smul_neg,sub_eq_add_neg,add_assoc] using Q

include q in
/-- Recover the degree constraint on every direction by interpolating on a dense pencil. -/
theorem restore (S : Finset (V F)) (k : 13/1000*R ≤ #S)
    (h : ∀ s ∈ S, good f s) : Legal f := by
  intro d y
  obtain ⟨x,p⟩ := pencil S d q k
  let T := hits S d x
  have n : 1 < #T := lt_trans (by norm_num : 1 < 918) p
  have m (i) (hi : i ∈ T) := h (shift d x i) (mem_filter.mp hi).2
  obtain ⟨i,j,hi,hj,e⟩ := one_lt_card_iff.mp n
  let w (r t : F) := f (shift y (shift d x r) t)
  have a (t : F) : Degree 918 (fun r => w r t) := by
    have J := diff_path q f (m i hi) (m j hj) (y+t • d) (t*(j-i)⁻¹)
    have K : shift d x j - shift d x i = (j-i) • x := by
      rw [shift,shift,sub_smul]
      abel
    rw [K] at J
    simp only [mul_smul, inv_smul_smul₀ (sub_ne_zero.mpr e.symm)] at J
    simpa only [w,shift,smul_add,add_assoc,smul_comm t] using J
  let E : T ↪ F := ⟨Subtype.val,Subtype.val_injective⟩
  have z := Degree.propagate E w a (by rw [Fintype.card_coe]; exact p)
    (m:=459) (fun i => m i.val i.prop y) 0
  simpa only [w,shift,zero_smul,add_zero] using z

end

/-! Raw line correction below mean error .172. -/

/-- Zero correction error fixes the function in the specified direction (sec:directions). -/
lemma unchanged {f : FunctionOn F} {s : V F} (h : err f s = 0) : f = improve f s := by
  have i := avg_zero univ_nonempty (lossAt f s) (fun x => miss_nn _ _)
    ((avg_univ _).trans h)
  funext x
  have j := i x (mem_univ _)
  by_contra e
  simp [lossAt,Grove.Decode.miss,e] at j

/-- Mean raw line error below 0.172 gives a legal label at relative distance at most one half
(sec:directions). -/
theorem correct (q : Fintype.card F = 2^18) (f : FunctionOn F)
    (h : (Pts).E (err f) < 172/1000) :
    ∃ g : Label F, distance f g.val ≤ 1/2 := by
  obtain ⟨g,S,k,t,p⟩ := minimum f q h
  have e := avg_zero (S:=S) (dense (by norm_num) k) (err g) (err_nn g) p
  refine ⟨⟨g,restore q g S k ?_⟩,t⟩
  intro s hs x
  have z := improve_degree g x s
  rw [← unchanged (e s hs)] at z
  exact z

end MIPStar.GapFormal.ScalePrice.Wide
