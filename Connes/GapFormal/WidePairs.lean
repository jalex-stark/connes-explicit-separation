import Connes.GapFormal.CorrectStatistic

/-! costdirections.tex. Increasing order and size of the sublevel set (sec:directions). -/
noncomputable section

namespace MIPStar.GapFormal.ScalePrice.Correction
open Signal (Draw)
open Wire Curve Grove.Decode Finset SumTest
open scoped Classical
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096

variable {F A I : Type} [Field F] [Fintype F]
local notation "Pts" => (Draw.uniform (Point F))
local notation "Par" => (Draw.uniform F)
local notation "δ₀" => Grove.Decode.miss

section
variable [Fintype A] (e : A → ℝ)

/-- List the errors in increasing order. -/
def increasing := order (fun j => -e j)

/-- Read the error at a natural rank and extend by zero past the end. -/
def stat (i : ℕ) := if h : i < Fintype.card A then e (increasing e ⟨i,h⟩) else 0

/-- Sorted errors are nonnegative. -/
lemma stat_nn (p : ∀ i, 0 ≤ e i) (i : ℕ) : 0 ≤ stat e i := by
  unfold stat
  split
  · exact p _
  · exact le_rfl

/-- Summing the sorted errors recovers the original sum. -/
lemma sum_stat : ∑ i ∈ range (Fintype.card A), stat e i = ∑ i, e i := by
  rw [← Fin.sum_univ_eq_sum_range,← (increasing e).sum_comp e]
  exact sum_congr rfl fun j _ => dif_pos j.isLt

/-- A small order statistic guarantees enough elements below the threshold. -/
lemma large_trim (i : ℕ) (h : i < Fintype.card A) {z : ℝ} (k : stat e i ≤ z) :
    i+1 ≤ #(trim univ e z) := by
  let j : Rank A := ⟨i,h⟩
  have g : (Iic j).image (increasing e) ⊆ trim univ e z := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    have m : -e (increasing e j) ≤ -e (increasing e b) :=
      desc (fun r => -e r) (mem_Iic.mp hb)
    rw [stat,dif_pos h] at k
    exact mem_filter.mpr ⟨mem_univ _, (neg_le_neg_iff.mp m).trans k⟩
  have t := card_le_card g
  rw [card_image_of_injective _ (increasing e).injective,Fin.card_Iic] at t
  exact t

end

/-! The starting set from the finite tail estimate. -/
section
variable [Fintype A] [Nonempty A] (e : A → ℝ)

/-- Choose at least 13108 directions with a uniform margin and controlled mean error
(sec:directions). -/
theorem select (q : Fintype.card A = 2^18) (p : ∀ i, 0 ≤ e i)
    (h : (Draw.uniform A).E e < 172/1000) :
    ∃ (S : Finset A) (t : ℝ), 13108 ≤ #S ∧ 0 < t ∧
      (∀ i ∈ S, e i ≤ Plane.cutoff-t) ∧ avg S e ≤ 172/1000 ∧
      unit^2 ≤ (#S:ℝ)*t^2 := by
  have q' : Fintype.card A = 262144 := q
  have k : (∑ i ∈ range 262144, stat e i) < 262144*(172/1000) := by
    rw [← q',sum_stat]
    rw [← avg_univ,avg,card_univ,div_lt_iff₀ (by positivity),q'] at h
    rw [mul_comm (262144:ℝ)]
    exact_mod_cast h
  obtain ⟨i,l,w,t⟩ := exists_stat (stat e) (stat_nn e p) k
  have z := large_trim e i (q'.symm ▸ w) t
  let S := trim univ e (Plane.cutoff-step i)
  have s : S.Nonempty := card_pos.mp (lt_of_lt_of_le (Nat.succ_pos _) z)
  refine ⟨S,step i,?_,step_pos i,fun _ hi => trim_le hi,?_,?_⟩
  · exact le_trans (Nat.succ_le_succ l) z
  · exact (trim_mean s).trans ((avg_univ e).le.trans h.le)
  · rw [← step_square i]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast z) (sq_nonneg _)

end

/-! Initial and subsequent numerical contraction rates (sec:directions). -/
section
variable {e a b : ℝ}

/-- Verify the upper bound on error after the first correction. -/
lemma initial_rate (h : e ≤ 172/1000) (k : unit^2 ≤ b)
    (c : a*b ≤ 17*(e*(1-e))) : a ≤ 373/10000 := by
  by_contra! g
  have p : 0 ≤ a := by linarith only [g]
  have w := mul_le_mul_of_nonneg_left k p
  unfold unit at w
  linarith only [w,c,h,g,sq_nonneg (e-172/1000)]

/-- Verify the contraction factor for subsequent corrections. -/
lemma next_rate (h : 4456 ≤ b)
    (c : a*(b*(Plane.cutoff-1/10)^2) ≤ 17*(e*(1-e))) (p : 0 ≤ a) :
    a ≤ e/3 := by
  unfold Plane.cutoff at c
  linarith only [mul_le_mul_of_nonneg_left h p,c,sq_nonneg e,p]

variable (f : FunctionOn F) (S : Finset F)

/-- The expected remaining error is nonnegative. -/
lemma after_nn : 0 ≤ after f S := avg_nn S (fun _ => error_nn _ _)

/-- Make the initial correction while retaining a large set of directions. -/
theorem first_move [CharP F 2] (q : Fintype.card F = 2^18)
    (h : (Par).E (err f) < 172/1000) :
    ∃ (S : Finset F) (s : F), 13108 ≤ #S ∧ err f s ≤ Plane.cutoff ∧
      error (improve f s) S ≤ 373/10000 := by
  obtain ⟨T,t,l,p,w,i,k⟩ := select _ q (err_nn f) h
  have n : T.Nonempty := card_pos.mp (by omega)
  obtain ⟨s,hs,e⟩ := choose_first f T n
  exact ⟨T,s,l,(w s hs).trans (sub_le_self _ p.le),e.trans
    (initial_rate i k (contract f T q n p.le w))⟩

end

/-! Movement and cardinality accounting (sec:directions). -/
section
variable (f g h : FunctionOn F)

/-- Uniform Hamming distance between two point functions. -/
def distance := apart (Pts) f g

/-- The uniform distance is nonnegative. -/
lemma distance_nn : 0 ≤ distance f g := (Pts).nn fun _ => miss_nn _ _

/-- Uniform distance satisfies the triangle inequality. -/
lemma distance_tri : distance f h ≤ distance f g + distance g h := by
  unfold distance apart
  rw [← Draw.add]
  exact (Pts).mono fun _ => miss_tri _ _ _

/-- Charge the movement of a single step to its directional error. -/
lemma moving (s : F) : distance f (improve g s) ≤ distance f g + err g s :=
  distance_tri f g (improve g s)

/-- Required number of retained directions as a function of remaining error. -/
def reserve (K : ℝ) (e : ℝ) := K*(34/100+50/3*e)

/-- The reserve keeps at least 4456 directions. -/
lemma reserved {K e : ℝ} (k : 13108 ≤ K) (p : 0 ≤ e) : 4456 ≤ reserve K e := by
  unfold reserve
  linarith only [k,mul_nonneg (show 0 ≤ K by linarith only [k]) p]

/-- The initial direction budget covers the reserve. -/
lemma reserve_start {K e : ℝ} (k : 0 ≤ K) (p : e ≤ 373/10000) :
    reserve K e ≤ K := by
  unfold reserve
  linarith only [k,mul_le_mul_of_nonneg_left p k]

/-- The next smaller reserve fits after trimming. -/
lemma reserve_next {K e s t : ℝ} (h : reserve K e ≤ s) (i : s ≤ K)
    (p : 0 ≤ e) (j : (s-t)*(1/10) ≤ s*e) :
    reserve K (2/5*e) ≤ t := by
  unfold reserve at h ⊢
  linarith only [h,mul_le_mul_of_nonneg_right i p,j]

end

/-! Invariant for the choice minimizing the remaining error (sec:directions). -/
section

/-- Keep K fixed at the starting size while trimming and correcting. -/
structure Stable (f : FunctionOn F) (K : ℝ) (g : FunctionOn F) (S : Finset F) : Prop where
  initial : 13108 ≤ K
  bound : (#S:ℝ) ≤ K
  kept : reserve K (error g S) ≤ (#S:ℝ)
  moved : distance f g + 6*error g S ≤ 1/2

variable {f g : FunctionOn F} {K : ℝ} {S : Finset F}

/-- A stable pair keeps at least 4456 directions. -/
lemma Stable.count (h : Stable f K g S) : 4456 ≤ #S := by
  exact_mod_cast (reserved h.initial (error_nn g S)).trans h.kept

/-- A stable direction set is nonempty. -/
lemma Stable.nonempty (h : Stable f K g S) : S.Nonempty := by
  have t := h.count
  exact card_pos.mp (by omega)

/-- Trimming at one tenth keeps enough directions for the next reserve. -/
lemma Stable.trimmed (h : Stable f K g S) :
    reserve K (2/5*error g S) ≤ (#(trim S (err g) (1/10)):ℝ) :=
  reserve_next h.kept h.bound (error_nn _ _) (trim_size h.nonempty (err_nn g))

/-- The first correction supplies a stable pair. -/
lemma Stable.start [CharP F 2] (q : Fintype.card F = 2^18) (h : (Par).E (err f) < 172/1000) :
    ∃ (K : ℝ) (g : FunctionOn F) (S : Finset F), Stable f K g S := by
  obtain ⟨T,s,n,i,k⟩ := first_move f q h
  refine ⟨#T,improve f s,T,by exact_mod_cast n,le_rfl,reserve_start (by positivity) k,?_⟩
  change err f s + 6*error (improve f s) T ≤ 1/2
  unfold Plane.cutoff at i
  linarith only [i,k]

end

/-! A simultaneous update of the point function and direction set. -/
section
variable {f g : FunctionOn F} {K : ℝ} {S : Finset F}

/-- Improve a stable pair while shrinking the remaining error by a factor of two fifths
(sec:directions). -/
theorem Stable.update [CharP F 2] (q : Fintype.card F = 2^18) (h : Stable f K g S) :
    ∃ (u : FunctionOn F) (T : Finset F), Stable f K u T ∧
      error u T ≤ 2/5*error g S := by
  let T := trim S (err g) (1/10)
  have c : 4456 ≤ (#T:ℝ) := (reserved h.initial (mul_nonneg (by norm_num)
    (error_nn _ _))).trans h.trimmed
  have n : T.Nonempty := card_pos.mp (by
    have k : 4456 ≤ #T := by exact_mod_cast c
    omega)
  have i : error g T ≤ error g S := trim_mean n
  have p : 0 ≤ Plane.cutoff-1/10 := by norm_num [Plane.cutoff]
  have b := next_rate c (contract g T q n p (fun j hj => by
    rw [sub_sub_cancel]; exact trim_le hj)) (after_nn g T)
  obtain ⟨s,_,w⟩ := choose_next g T n
  have r : error (improve g s) T ≤ 2/5*error g S := by
    linarith only [err_nn g s,w,b,i]
  refine ⟨improve g s,T,⟨h.initial,?_,?_,?_⟩,r⟩
  · have z : #T ≤ #S := card_le_card trim_sub
    exact le_trans (by exact_mod_cast z : (#T:ℝ) ≤ #S) h.bound
  · refine le_trans ?_ h.trimmed
    apply mul_le_mul_of_nonneg_left _ (by linarith only [h.initial])
    linarith only [r]
  · linarith only [moving f g s,h.moved,w,b,i,error_nn (improve g s) T]

end

/-! Minimize over finite feasible pairs in place of an infinite iteration. -/
section
variable (f : FunctionOn F)

/-- A stable pair of minimal error must have zero error (sec:directions). -/
theorem minimum [CharP F 2] (q : Fintype.card F = 2^18) (h : (Par).E (err f) < 172/1000) :
    ∃ (g : FunctionOn F) (S : Finset F),
      4456 ≤ #S ∧ distance f g ≤ 1/2 ∧ error g S = 0 := by
  obtain ⟨K,g,S,z⟩ := Stable.start q h
  let U := univ.filter fun a : FunctionOn F × Finset F => Stable f K a.1 a.2
  have p : U.Nonempty := ⟨(g,S),mem_filter.mpr ⟨mem_univ _,z⟩⟩
  obtain ⟨⟨u,T⟩,i,j⟩ := exists_min_image U (fun a => error a.1 a.2) p
  have k : Stable f K u T := (mem_filter.mp i).2
  obtain ⟨v,R,w,t⟩ := Stable.update q k
  have y : error u T ≤ error v R := j (v,R) (mem_filter.mpr ⟨mem_univ _,w⟩)
  exact ⟨u,T,k.count,by linarith only [k.moved,error_nn u T],
    by linarith only [error_nn u T,y,t]⟩

/-- A nonnegative function of zero subset average vanishes on that subset (sec:directions). -/
lemma avg_zero {S : Finset A} (s : S.Nonempty) (v : A → ℝ) (h : ∀ i, 0 ≤ v i)
    (k : avg S v = 0) : ∀ i ∈ S, v i = 0 := by
  apply (sum_eq_zero_iff_of_nonneg (fun i _ => h i)).mp
  rw [← avg_sum s,k,mul_zero]

end

/-! costdirections.tex and costrank.tex. Classical degree-fourteen decoder. -/

/-- A correction of zero cost leaves the point function unchanged (sec:directions). -/
lemma unchanged {f : FunctionOn F} {s : F} (h : err f s = 0) : f = improve f s := by
  have i := avg_zero univ_nonempty (lossAt f s) (fun x => miss_nn _ _)
    ((avg_univ _).trans h)
  funext x
  have j := i x (mem_univ _)
  by_contra e
  simp [lossAt,Grove.Decode.miss,e] at j

/-- Mean error below 0.172 gives a legal label at relative distance at most one half
(sec:directions). -/
theorem correct [CharP F 2] (q : Fintype.card F = 2^18) (f : FunctionOn F)
    (h : (Par).E (err f) < 172/1000) :
    ∃ g : Codes.Label F, distance f g.val ≤ 1/2 := by
  obtain ⟨g,S,k,t,p⟩ := minimum f q h
  have e := avg_zero (S:=S) (card_pos.mp (by omega)) (err g) (err_nn g) p
  refine ⟨⟨g,Codes.restore S (by omega) g ?_⟩,t⟩
  intro s hs x
  have z := improve_degree g x s
  rw [← unchanged (e s hs)] at z
  exact z

/-- Every law at the Scale Price threshold has a decoded legal label with the
exact univariate root and incidence errors of eq:momentgoal. -/
theorem collision [CharP F 2] (q : Fintype.card F = 2^18) : Grove.Decode.Collision F := by
  intro ρ h
  have k := modes ρ q h
  rw [← err_avg] at k
  obtain ⟨g,i⟩ := correct q (mode ρ) k
  exact recover_near ρ g q h i

end MIPStar.GapFormal.ScalePrice.Correction

/-! Nearest polynomial at each affine line, with fixed ties (sec:directions). -/
namespace MIPStar.GapFormal.ScalePrice.Wide
open Signal (Draw)
open Wire Grove.Decode Finset SumTest
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {F A I : Type} [Field F] [Fintype F]
local notation "Par" => (Draw.uniform F)
local notation "δ₀" => Grove.Decode.miss

section

/-- The raw point space with 153 field coordinates. -/
abbrev V (F : Type) := Fin 153 → F
/-- Coefficient vectors for degree at most 459. -/
abbrev Answer (F : Type) := Fin (459+1) → F
/-- Scalar functions on the raw point space. -/
abbrev FunctionOn (F : Type) := V F → F

local notation "Pts" => (Draw.uniform (V F))
local notation "Lns" => (Draw.uniform (V F × V F))
local notation "Dirs" => (Draw.uniform (V F × F))

/-- Evaluate a raw polynomial answer. -/
def readAt (t : F) : Answer F → F := evalAt (n:=459) t

/-- Average a scalar function along the given direction. -/
def along (f : V F → ℝ) (s : V F) (x : V F) := (Par).E fun t => f (shift x s t)

/-- Averaging along a direction preserves the uniform point mean. -/
lemma along_E (f : V F → ℝ) (s : V F) : (Pts).E (along f s) = (Pts).E f := by
  have d (t : F) : (Pts).E (fun x => f (shift x s t)) = (Pts).E f :=
    uniform_equiv (Equiv.addRight (t • s)) f
  unfold along
  rw [Draw.flip]
  simp only [d,Draw.const]

/-- Choose a parameter from a nonzero coordinate with zero as default. -/
def param (s x : V F) :=
  if h : ∃ i, s i ≠ 0 then x h.choose / s h.choose else 0

omit [Fintype F] in
/-- For a nonzero direction translation adds the corresponding parameter. -/
lemma param_shift {s : V F} (a : s ≠ 0) (x : V F) (t : F) :
    param s (shift x s t) = param s x+t := by
  have h : ∃ i, s i ≠ 0 := by
    by_contra! k
    exact a (funext k)
  simp only [param,dif_pos h,shift,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_div,
    mul_div_cancel_right₀ _ h.choose_spec]

/-- Choose a line name through the point in the given direction. -/
def name (x s : V F) := (x-param s x • s,s)
omit [Fintype F] in
/-- Express translation by a change of the chosen parameter. -/
lemma run_shift (x s : V F) (t : F) :
    shift x s t = run (name x s) (param s x+t) := by
  simp only [shift,run,name,add_smul]
  abel

omit [Fintype F] in
/-- Translation along one direction preserves the chosen line name. -/
lemma same_name {s : V F} (a : s ≠ 0) (x : V F) (t : F) :
    name (shift x s t) s = name x s := by
  rw [name,param_shift a,add_smul,shift,name]
  congr 1
  abel

variable (f : FunctionOn F)
/-- Error of the closest degree 459 answer on a line. -/
def errLine (w : V F × V F) := 1-best (Par) readAt (f ∘ run w)
/-- Choose one closest answer with fixed ties. -/
def report (w : V F × V F) := closest (Par) readAt (f ∘ run w)
/-- Correct using the canonical line and leave zero directions unchanged. -/
def improve (s x : V F) :=
  if s = 0 then f x else readAt (param s x) (report f (name x s))
/-- Pointwise cost of a raw directional correction. -/
def lossAt (s : V F) (x : V F) := δ₀ (f x) (improve f s x)
/-- Mean error of one raw direction. -/
def err (s : V F) := (Pts).E (lossAt f s)

/-- The directional error is nonnegative. -/
lemma err_nn (s : V F) : 0 ≤ err f s := (Pts).nn fun _ => miss_nn _ _
/-- The directional error is at most one. -/
lemma err_cap (s : V F) : err f s ≤ 1 :=
  ((Pts).mono (fun x => miss_cap (f x) (improve f s x))).trans ((Pts).const 1).le

/-- Compute the variance of the indicator of a change. -/
lemma err_var (s : V F) : Moving.variance (Pts) (lossAt f s) = err f s*(1-err f s) := by
  have k (x : V F) : (lossAt f s x)^2 = lossAt f s x := by
    unfold lossAt Grove.Decode.miss
    split <;> norm_num
  simp only [Moving.variance,k,err]
  ring

/-- Express disagreement with a report by its agreement rate. -/
lemma word_err (w : V F × V F) (r : Answer F) :
    (Par).E (fun t => δ₀ (f (run w t)) (readAt t r)) =
      1-agrees (Par) readAt (f ∘ run w) r := by
  unfold Grove.Decode.agrees
  conv_rhs => lhs; rw [← (Par).const 1]
  rw [← Draw.sub]
  refine (Par).cong fun t => ?_
  rw [miss_swap]
  simp only [Function.comp_apply,Grove.Decode.miss]
  split <;> norm_num

/-- Compare the nearest answer to any degree 459 candidate. -/
lemma nearest_line (w : V F × V F) (g : F → F) (h : Degree 459 g) :
    errLine f w ≤ (Par).E fun t => δ₀ (f (run w t)) (g t) := by
  obtain ⟨r,e⟩ := h.letters
  have i : g = fun t => readAt t r := funext fun t => (e t).symm
  rw [i,word_err]
  exact sub_le_sub_left (agrees_le (Par) readAt (f ∘ run w) r) _

end

/-! Reparameterization within a raw direction (sec:directions). -/
local notation "Pts" => (Draw.uniform (V F))
local notation "Lns" => (Draw.uniform (V F × V F))
local notation "Dirs" => (Draw.uniform (V F × F))

section
variable (f : FunctionOn F) (x s : V F)

/-- Read the corrected value after a parameter translation. -/
lemma improve_shift (a : s ≠ 0) (t : F) :
    improve f s (shift x s t) = readAt (param s x+t) (report f (name x s)) := by
  rw [improve,if_neg a,same_name a,param_shift a]

/-- The correction has degree at most 459 on the chosen direction. -/
lemma improve_degree :
    Degree 459 (fun t : F => improve f s (shift x s t)) := by
  by_cases a : s = 0
  · simp only [a,shift,smul_zero,add_zero]
    exact Degree.const _ _
  simp only [improve_shift f x s a]
  have k : Degree 459 (fun t => readAt t (report f (name x s))) :=
    ⟨poly (n:=459) (report f (name x s)),poly_degree _,fun _ => rfl⟩
  exact k.compose ((Degree.const 1 (param s x)).add Degree.identity)

/-- The line average of correction error equals the optimal line error. -/
lemma along_loss (a : s ≠ 0) : along (lossAt f s) s x = errLine f (name x s) := by
  let w := name x s
  rw [along]
  simp only [lossAt,improve_shift f x s a]
  simp only [run_shift x s]
  rw [errLine,best,← word_err]
  conv_rhs => rw [← uniform_equiv (Equiv.addLeft (param s x))]
  simp only [Equiv.coe_addLeft,report]

/-- The directional correction minimizes error on each translated line. -/
lemma along_opt (g : F → F) (h : Degree 459 g) :
    along (lossAt f s) s x ≤ (Par).E fun u => δ₀ (f (shift x s u)) (g u) := by
  by_cases b : s = 0
  · simp only [b,along,lossAt,improve,if_true,Grove.Decode.miss,Draw.const]
    exact Draw.nn _ fun _ => miss_nn _ _
  rw [along_loss f x s b]
  have a : Degree 1 (fun t => t+(-param s x)) :=
    Degree.identity.add (Degree.const 1 _)
  have k := nearest_line f (name x s) _ (h.compose a)
  rw [← uniform_equiv (Equiv.addLeft (param s x))] at k
  simpa only [Equiv.coe_addLeft,show ∀ u, param s x+u+(-param s x) = u by intro u; abel,
    run_shift] using k

/-- The average directional error is at most the uniform line error. -/
lemma err_avg : (Pts).E (err f) ≤ (Lns).E (errLine f) := by
  rw [uniform_prod,Draw.flip (Pts) (Pts) (fun x s => errLine f (x,s))]
  refine (Pts).mono fun s => ?_
  rw [err,← along_E (lossAt f s) s]
  refine (Pts).mono fun x => ?_
  have k := along_opt f x s (fun t => readAt t (report f (x,s)))
    ⟨poly (n:=459) (report f (x,s)),poly_degree _,fun _ => rfl⟩
  exact k.trans_eq (word_err f (x,s) _)

end

/-! Average the plane comparison in each pair of directions (sec:directions). -/

/-- Variance of the conditional mean along a raw direction. -/
def lineVar (f : V F → ℝ) (s : V F) := (Pts).E fun x => (along f s x-(Pts).E f)^2

section
variable (f : FunctionOn F) (x s : V F)
variable (r : V F)
/-- Read a raw point function on a translated two-direction grid. -/
def view : Plane.Grid F := fun u v => f (shift (shift x r v) s u)

omit [Fintype F] in
/-- Swapping the directions transposes the grid. -/
lemma swapped : Plane.rev (view f x s r) = view f x r s := by
  funext u v
  exact congrArg f (other x r u s v)

/-- The chosen correction gives a nearest row approximation. -/
lemma nearest : Plane.Nearest 459 (view f x s r) (view (improve f s) x s r) := by
  refine ⟨fun y => improve_degree f (shift x r y) s,?_⟩
  intro k hk y
  exact along_opt f (shift x r y) s _ (hk y)

/-- The other correction gives a nearest column approximation. -/
lemma column :
    Plane.Nearest 459 (Plane.rev (view f x s r)) (view (improve f r) x r s) := by
  rw [swapped]
  exact nearest f x r s

end

variable (f : FunctionOn F) (s r : V F)

/-- Averaging the grid cost gives the directional error. -/
lemma view_gap :
    (Pts).E (fun x => Plane.gap (view f x s r) (view (improve f s) x s r)) = err f s :=
  (along_E (along (lossAt f s) s) r).trans (along_E (lossAt f s) s)

/-- Averaging grid deviations gives the conditional variance. -/
lemma view_dev : (Pts).E (fun x =>
    Plane.dev (view f x s r) (view (improve f r) x s r) (err f r)) =
    lineVar (lossAt f r) s :=
  along_E (fun x => (along (lossAt f r) s x - err f r)^2) r

/-- Apply the raw grid comparison on a translated plane. -/
lemma plane (q : Fintype.card F = 2^18) (x : V F) {t : ℝ} (p : 0 ≤ t)
    (u : err f r ≤ Two.cutoff-t) (v : err f s ≤ Two.cutoff-t) :
    (Plane.gap (view (improve f r) x s r) (view (improve (improve f r) s) x s r) +
    Plane.gap (view (improve f s) x r s) (view (improve (improve f s) r) x r s))*t^2 ≤
      Plane.dev (view f x s r) (view (improve f r) x s r) (err f r) +
      Plane.dev (view f x r s) (view (improve f s) x r s) (err f s) := by
  have k := Plane.contract Two.limits q (nearest f x s r) (column f x s r)
    (column (improve f r) x r s) (column (improve f s) x s r) p u v
  simp only [swapped] at k
  exact k

/-- Bound the sum of both orders of correction by directional variances. -/
lemma pair_bound (q : Fintype.card F = 2^18) (f : FunctionOn F) (s r : V F)
    {t : ℝ} (p : 0 ≤ t)
    (u : err f r ≤ Two.cutoff-t) (v : err f s ≤ Two.cutoff-t) :
    (err (improve f r) s+err (improve f s) r)*t^2 ≤
      lineVar (lossAt f r) s+lineVar (lossAt f s) r := by
  have k := (Pts).mono fun x => plane f s r q x p u v
  rw [Draw.scale',Draw.add,Draw.add,view_gap,view_gap,view_dev,view_dev] at k
  exact k

end MIPStar.GapFormal.ScalePrice.Wide
