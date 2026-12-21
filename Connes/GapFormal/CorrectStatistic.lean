import Connes.GapFormal.WideLine

/-! costdirections.tex. Translate along a fixed direction without changing the law (sec:directions). -/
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

/-- Translate a point along the specified slope. -/
def shift (x : Point F) (s t : F) := x+t • direction s

omit [Fintype F] in
/-- Translations in a single direction add. -/
lemma twice (x : Point F) (s t u : F) :
    shift (shift x s t) s u = shift x s (t+u) := by
  rw [shift,shift,shift,add_smul,add_assoc]

omit [Fintype F] in
/-- Translations along different directions commute. -/
lemma other (x : Point F) (s t u v : F) :
    shift (shift x s t) u v = shift (shift x u v) s t := by
  unfold shift
  exact add_right_comm ..

omit [Fintype F] in
/-- Translate by moving the parameter on the same named line. -/
lemma run_shift (x : Point F) (s t : F) :
    shift x s t = run (name x s) (x 0+t) := by
  unfold shift
  conv_lhs => lhs; rw [← line_point x s]
  rw [run,run,Curve.slope,add_smul,add_assoc]

omit [Fintype F] in
/-- A translation preserves the name of its line. -/
lemma same_name (x : Point F) (s t : F) : name (shift x s t) s = name x s := by
  rw [run_shift]
  simpa only [Curve.slope] using point_line (name x s) (x 0+t)

/-- Average a scalar function along a translated direction. -/
def along (f : Point F → ℝ) (s : F) (x : Point F) := (Par).E fun t => f (shift x s t)

/-- The line mean is invariant under translations on its line. -/
lemma along_const (f : Point F → ℝ) (s : F) (x : Point F) (t : F) :
    along f s (shift x s t) = along f s x := by
  simp only [along,twice]
  exact uniform_equiv (Equiv.addLeft t) (fun u => f (shift x s u))

/-- Translation preserves the uniform point measure. -/
lemma preserved (f : Point F → ℝ) (s t : F) :
    (Pts).E (fun x => f (shift x s t)) = (Pts).E f :=
  uniform_equiv (Equiv.addRight (t • direction s)) f

/-- Averaging along a direction preserves the uniform mean. -/
lemma along_E (f : Point F → ℝ) (s : F) : (Pts).E (along f s) = (Pts).E f := by
  unfold along
  rw [Draw.flip]
  simp only [preserved,Draw.const]

end

/-! The line mean is the conditional expectation given the intercept (sec:directions). -/
section
variable (f : Point F → ℝ) (s : F)

/-- Average along the line with a given slope and intercept. -/
def atBase (b : Tail F) := (Par).E fun t => f (run (Fin.cons s b) t)

/-- The directional mean depends only on the intercept. -/
lemma as_base (x : Point F) : along f s x = atBase f s (base s x) := by
  simp only [along,run_shift]
  exact uniform_equiv (Equiv.addLeft (x 0)) (fun t => f (run (name x s) t))

/-- A uniform point gives a uniform intercept at a fixed slope. -/
lemma base_E [CharP F 2] (g : Tail F → ℝ) :
    (Pts).E (fun x => g (base s x)) = (Draw.uniform (Tail F)).E g :=
  Mixing.pullback_mean (fun t : F => probe t) s g

/-- Transfer a function of the conditional mean to intercept coordinates. -/
lemma eval_base [CharP F 2] (g : ℝ → ℝ) :
    (Draw.uniform (Tail F)).E (fun b => g (atBase f s b)) =
    (Pts).E (fun x => g (along f s x)) := by
  simp only [as_base,base_E s (fun b => g (atBase f s b))]

/-- Pairing with a line mean gives the second moment of that mean. -/
lemma project : (Pts).E (fun x => f x*along f s x) =
    (Pts).E (fun x => (along f s x)^2) := by
  rw [← along_E (fun x => f x*along f s x) s]
  refine (Pts).cong fun x => ?_
  rw [along]
  simp only [along_const,Draw.scale']
  rw [pow_two]
  rfl

end

/-! Moments of a conditional average on a slope subset (sec:directions). -/
section
variable [Fintype I] [Nonempty I] (f : Point F → ℝ) (m : I → F)
local notation "Dirs" => (Draw.uniform I)

/-- Average conditional line means over a family of slopes. -/
def mix (x : Point F) := (Dirs).E fun i => along f (m i) x
/-- Variance of the conditional mean at one slope. -/
def lineVar (s : F) := (Pts).E fun x => (along f s x-(Pts).E f)^2
/-- Mean of the conditional variances over the slope family. -/
def spread := (Dirs).E fun i => lineVar f (m i)

/-- The mixture of conditional means has the original mean. -/
lemma mix_E : (Pts).E (mix f m) = (Pts).E f := by
  unfold mix
  rw [Draw.flip]
  simp only [along_E,Draw.const]

/-- Compute the directional variance from the second moment. -/
lemma lineVar_eq (s : F) :
    lineVar f s = (Pts).E (fun x => (along f s x)^2)-((Pts).E f)^2 := by
  have i := dist_moment (Pts) (along f s)
  rw [along_E] at i
  exact i

/-- The centered pairing with the mixture equals mean directional variance. -/
lemma mixed_inner :
    (Pts).E (fun x => f x * mix f m x) - (Pts).E f*(Pts).E (mix f m) = spread f m := by
  rw [mix_E,← pow_two]
  simp only [mix,← Draw.scale]
  rw [Draw.flip]
  simp only [project,spread,lineVar_eq,Draw.sub,Draw.const]

/-- Compute mean directional variance on the slope and intercept space. -/
lemma spread_eq [CharP F 2] :
    Moving.variance (Draw.uniform (I × Tail F)) (fun z => atBase f (m z.1) z.2) =
      spread f m := by
  simp only [Moving.variance,uniform_prod]
  have k (i : I) : (Draw.uniform (Tail F)).E (atBase f (m i)) = (Pts).E f :=
    (eval_base f (m i) id).trans (along_E f _)
  simp only [eval_base f _ (fun t => t^2),k,Draw.const,spread,lineVar_eq,Draw.sub]

/-! Mean conditional variance bound by adjointness. -/
variable [CharP F 2]

/-- Bound the variance of the mixture using a family of distinct slopes (sec:directions). -/
theorem mix_bound (h : Function.Injective m) :
    Moving.variance (Pts) (mix f m) ≤ (17/Fintype.card I)*spread f m := by
  have k := Curve.weighted (chartId F) h (fun i => atBase f (m i))
  rw [spread_eq f m] at k
  have e : mix f m = fun x => (Dirs).E
      (fun i => atBase f (m i) (base (m i) (chartId F x))) :=
    funext fun x => (Dirs).cong fun i => as_base f (m i) x
  rw [e]
  exact k

/-- Use adjointness to bound mean directional variance by the original variance (sec:directions). -/
theorem reverse_bound (h : Function.Injective m) :
    spread f m ≤ (17/Fintype.card I)*Moving.variance (Pts) f := by
  have p : (0:ℝ) < 17/Fintype.card I := by positivity
  have k := young (Pts) f (mix f m) p
  rw [mixed_inner] at k
  have t := (inv_mul_le_iff₀ p).mpr (mix_bound f m h)
  linarith only [k,t,le_abs_self (spread f m)]

end

/-! Choose nearest reports with fixed ties in each direction (sec:directions). -/
section

/-- Field-valued function on points. -/
abbrev FunctionOn (F : Type) := Point F → F

variable (f : FunctionOn F)

/-- Choose a nearest legal report on a given line with fixed ties. -/
def report (w : Line F) := closest (Par) readAt (f ∘ run w)
/-- Replace each value by its nearest line prediction at a given slope. -/
def improve (s : F) (x : Point F) := readAt (x 0) (report f (name x s))
/-- Pointwise mismatch introduced by the directional correction. -/
def lossAt (s : F) (x : Point F) := δ₀ (f x) (improve f s x)
/-- Mean cost of one directional correction. -/
def err (s : F) := (Pts).E (lossAt f s)

/-- Correction cost is nonnegative. -/
lemma err_nn (s : F) : 0 ≤ err f s := (Pts).nn fun _ => miss_nn _ _
/-- Correction cost is at most one. -/
lemma err_cap (s : F) : err f s ≤ 1 :=
  ((Pts).mono (fun x => miss_cap (f x) (improve f s x))).trans ((Pts).const 1).le

/-- Compute the variance of the Boolean correction error. -/
lemma err_var (s : F) : Moving.variance (Pts) (lossAt f s) = err f s*(1-err f s) := by
  have k (x : Point F) : (lossAt f s x)^2 = lossAt f s x := by
    unfold lossAt Grove.Decode.miss
    split <;> norm_num
  simp only [Moving.variance,k,err]
  ring

/-- Express a report's disagreement as one minus its agreement. -/
lemma word_err (w : Line F) (r : Word F) :
    (Par).E (fun t => δ₀ (f (run w t)) (readAt t r)) =
      1-agrees (Par) readAt (f ∘ run w) r := by
  unfold Grove.Decode.agrees
  conv_rhs => lhs; rw [← (Par).const 1]
  rw [← Draw.sub]
  refine (Par).cong fun t => ?_
  rw [miss_swap]
  simp only [Function.comp_apply,Grove.Decode.miss]
  split <;> norm_num

/-- The best report costs at most any bounded-degree candidate. -/
lemma nearest_line (w : Line F) (g : F → F) (h : Degree 14 g) :
    errLine f w ≤ (Par).E fun t => δ₀ (f (run w t)) (g t) := by
  obtain ⟨r,e⟩ := h.letters
  have i : g = fun t => readAt t r := funext fun t => (e t).symm
  rw [i,word_err]
  exact sub_le_sub_left (agrees_le (Par) readAt (f ∘ run w) r) _

end

/-! Parameter translation of the chosen nearest report (sec:directions). -/
section
variable (f : FunctionOn F) (x : Point F) (s : F)

/-- Evaluate the chosen correction along its line after translation. -/
lemma improve_shift (t : F) :
    improve f s (shift x s t) = readAt (x 0+t) (report f (name x s)) := by
  rw [improve,same_name,run_shift,param]

/-- The corrected function has degree at most fourteen along the chosen slope. -/
lemma improve_degree :
    Degree 14 (fun t => improve f s (shift x s t)) := by
  simp only [improve_shift]
  have k : Degree 14 (fun t => readAt t (report f (name x s))) :=
    ⟨poly (n:=14) (report f (name x s)),poly_degree _,fun _ => rfl⟩
  exact k.compose ((Degree.const 1 (x 0)).add Degree.identity)

/-- The conditional discrepancy equals nearest report error on that line. -/
lemma along_loss : along (lossAt f s) s x = errLine f (name x s) := by
  let w := name x s
  rw [along]
  simp only [lossAt,improve_shift]
  simp only [run_shift]
  exact (uniform_equiv (Equiv.addLeft (x 0)) (fun t => δ₀ (f (run w t))
    (readAt t (report f w)))).trans (word_err f w _)

/-- Compute directional correction cost by averaging the line errors. -/
lemma err_line : err f s = (Pts).E (fun y => errLine f (name y s)) := by
  rw [err,← along_E _ s]
  exact (Pts).cong fun y => along_loss f y s

/-- Mean correction cost over slopes equals uniform line error. -/
lemma err_avg : (Par).E (err f) = (Draw.uniform (Line F)).E (errLine f) := by
  have k := incident (fun (_ : Point F) w => errLine f w)
  simp only [Draw.const] at k
  unfold err
  rw [← k,Draw.flip (Pts) (Par)]
  exact (Par).cong fun t => err_line f t

/-! Directional correction on each translated plane (sec:directions). -/

/-- The directional correction minimizes error against every legal translated polynomial. -/
lemma along_opt (g : F → F) (h : Degree 14 g) :
    along (lossAt f s) s x ≤ (Par).E fun u => δ₀ (f (shift x s u)) (g u) := by
  rw [along_loss]
  have a : Degree 1 (fun t => t+(-x 0)) := Degree.identity.add (Degree.const 1 _)
  have k := nearest_line f (name x s) _ (h.compose a)
  rw [← uniform_equiv (Equiv.addLeft (x 0))] at k
  simpa only [Equiv.coe_addLeft,show ∀ u, x 0+u+(-x 0) = u by intro u; abel,run_shift] using k

variable (r : F)
/-- Read a point function on a plane along two chosen directions. -/
def view : Plane.Grid F := fun u v => f (shift (shift x r v) s u)

omit [Fintype F] in
/-- Exchanging the directions transposes the plane. -/
lemma swapped : Plane.rev (view f x s r) = view f x r s := by
  funext u v
  exact congrArg f (other x r u s v)

/-- The chosen directional correction is rowwise nearest on the plane. -/
lemma nearest : Plane.Nearest 14 (view f x s r) (view (improve f s) x s r) := by
  refine ⟨fun y => improve_degree f (shift x r y) s,?_⟩
  intro k hk y
  exact along_opt f (shift x r y) s _ (hk y)

/-- The transverse correction is nearest after swapping the axes. -/
lemma column :
    Plane.Nearest 14 (Plane.rev (view f x s r)) (view (improve f r) x r s) := by
  rw [swapped]
  exact nearest f x r s

end

/-! Average the plane comparison over arbitrary translations (sec:directions). -/
section
variable (f : FunctionOn F) (s r : F)

/-- Averaging plane discrepancy over translations recovers directional error. -/
lemma view_gap :
    (Pts).E (fun x => Plane.gap (view f x s r) (view (improve f s) x s r)) = err f s :=
  (along_E (along (lossAt f s) s) r).trans (along_E (lossAt f s) s)

/-- Mean plane deviation is the variance of conditional line errors. -/
lemma view_dev : (Pts).E (fun x =>
    Plane.dev (view f x s r) (view (improve f r) x s r) (err f r)) =
    lineVar (lossAt f r) s :=
  along_E (fun x => (along (lossAt f r) s x - err f r)^2) r

/-- Apply the plane comparison to a pair of directional corrections. -/
lemma plane (q : Fintype.card F = 2^18) (x : Point F) {t : ℝ} (p : 0 ≤ t)
    (u : err f r ≤ Plane.cutoff-t) (v : err f s ≤ Plane.cutoff-t) :
    (Plane.gap (view (improve f r) x s r) (view (improve (improve f r) s) x s r) +
    Plane.gap (view (improve f s) x r s) (view (improve (improve f s) r) x r s))*t^2 ≤
      Plane.dev (view f x s r) (view (improve f r) x s r) (err f r) +
      Plane.dev (view f x r s) (view (improve f s) x r s) (err f s) := by
  have k := Plane.contract Plane.limits q (nearest f x s r) (column f x s r)
    (column (improve f r) x r s) (column (improve f s) x s r) p u v
  simp only [swapped] at k
  exact k

end

/-! Average both orders including the diagonal. -/

/-- Bound both orders of correction by the directional variances (sec:directions). -/
lemma pair (q : Fintype.card F = 2^18) (f : FunctionOn F) (s r : F)
    {t : ℝ} (p : 0 ≤ t)
    (u : err f r ≤ Plane.cutoff-t) (v : err f s ≤ Plane.cutoff-t) :
    (err (improve f r) s+err (improve f s) r)*t^2 ≤
      lineVar (lossAt f r) s+lineVar (lossAt f s) r := by
  have k := (Pts).mono fun x => plane f s r q x p u v
  rw [Draw.scale',Draw.add,Draw.add,view_gap,view_gap,view_dev,view_dev] at k
  exact k

/-- Exchange the order of a pair of independent draws in the two-term bound (sec:directions). -/
lemma ordered [Fintype I] (p : Draw I) (x y : I → I → ℝ) (k : ℝ)
    (h : ∀ i j, (x i j+x j i)*k ≤ y i j+y j i) :
    p.E (fun i => p.E (x i))*k ≤ p.E (fun i => p.E (y i)) := by
  have i := p.mono fun i => p.mono (h i)
  simp only [p.scale',p.add] at i
  linarith only [i,p.flip p y,
    congrArg (fun z => z*k) (p.flip p x)]

/-! costdirections.tex, eq:contract. Contraction on injectively indexed directions. -/
section
variable [Fintype I] [Nonempty I] (f : FunctionOn F) (m : I → F)
local notation "Dirs" => (Draw.uniform I)

/-- Average correction error over the indexed directions. -/
def eta := (Dirs).E fun i => err f (m i)

/-- Bound the mean variance of mismatch indicators by the variance at the mean error. -/
lemma indicator : (Dirs).E (fun i => Moving.variance (Pts) (lossAt f (m i))) ≤
    eta f m*(1-eta f m) := by
  have k := sub_nonneg.mp (variance_pos (Dirs) (fun i => err f (m i)))
  simp only [err_var,show ∀ x : ℝ, x*(1-x) = x-x^2 by intro x; ring,Draw.sub,eta]
  linarith only [k]

/-- One step, including the mean-square improvement from costmean.tex. -/
theorem ordered_contract [CharP F 2] (q : Fintype.card F = 2^18) (h : Function.Injective m)
    {t : ℝ} (p : 0 ≤ t) (e : ∀ i, err f (m i) ≤ Plane.cutoff-t) :
    (Dirs).E (fun i => eta (improve f (m i)) m)*t^2 ≤
      (17/Fintype.card I)*(eta f m*(1-eta f m)) := by
  have k := ordered (Dirs) (fun i j => err (improve f (m i)) (m j))
    (fun i j => lineVar (lossAt f (m i)) (m j)) (t^2)
    (fun i j => pair q f _ _ p (e i) (e j))
  have g := (Dirs).mono fun i => reverse_bound (lossAt f (m i)) m h
  rw [Draw.scale] at g
  exact k.trans (g.trans (mul_le_mul_of_nonneg_left (indicator f m) (by positivity)))

end

/-! Conditional means on nonempty finite sets (sec:directions). -/

/-- Uniform average on a finite subset. -/
def avg (S : Finset A) (f : A → ℝ) := (∑ i ∈ S, f i)/(#S:ℝ)

/-- The real cardinality of a nonempty subset is positive. -/
lemma real_size {S : Finset A} (h : S.Nonempty) : (0:ℝ) < #S :=
  by exact_mod_cast card_pos.mpr h

/-- Identify the finite subset average with a uniform expectation. -/
lemma avg_eq (S : Finset A) [Nonempty S] (f : A → ℝ) :
    avg S f = (Draw.uniform S).E fun i => f i.val := by
  simp only [avg,Draw.E,Draw.uniform,Fintype.card_coe,← Finset.mul_sum,div_eq_inv_mul]
  exact congrArg _ (Finset.sum_attach S f).symm

/-- Multiplying the average by the cardinality recovers the sum. -/
lemma avg_sum {S : Finset A} (h : S.Nonempty) (f : A → ℝ) :
    (#S:ℝ)*avg S f = ∑ i ∈ S, f i := mul_div_cancel₀ _ (real_size h).ne'

/-- Some member has value at most the subset average. -/
lemma exists_le_avg {S : Finset A} (h : S.Nonempty) (f : A → ℝ) :
    ∃ i ∈ S, f i ≤ avg S f := by
  obtain ⟨i,hi,e⟩ := exists_min_image S f h
  refine ⟨i,hi,(le_div_iff₀ (real_size h)).mpr ?_⟩
  have k := sum_le_sum e
  simpa only [sum_const,nsmul_eq_mul,mul_comm] using k

/-- A nonnegative function has a nonnegative subset average. -/
lemma avg_nn (S : Finset A) {f : A → ℝ} (h : ∀ i, 0 ≤ f i) :
    0 ≤ avg S f := div_nonneg (sum_nonneg fun _ _ => h _) (by positivity)

/-- Averaging over the full set gives the uniform expectation. -/
lemma avg_univ [Fintype A] [Nonempty A] (f : A → ℝ) :
    avg univ f = (Draw.uniform A).E f := by
  simp only [avg,Draw.E,Draw.uniform,card_univ,← Finset.mul_sum,div_eq_inv_mul]

/-! Discarding errors above a threshold decreases the mean (sec:directions). -/
section

/-- Retain exactly the elements with value below or at the threshold. -/
def trim (S : Finset A) (f : A → ℝ) (z : ℝ) := S.filter fun i => f i ≤ z

variable {S : Finset A} {f : A → ℝ} {z : ℝ}

/-- Trimming selects a subset. -/
lemma trim_sub : trim S f z ⊆ S := filter_subset _ _
/-- Every retained element satisfies the threshold. -/
lemma trim_le {i : A} (h : i ∈ trim S f z) : f i ≤ z := (mem_filter.mp h).2

/-- A discarded element strictly exceeds the threshold. -/
lemma outside_trim {i : A} (hi : i ∈ S) (h : i ∉ trim S f z) : z < f i :=
  lt_of_not_ge (fun k => h (mem_filter.mpr ⟨hi,k⟩))

/-- Removing the high values cannot increase the mean. -/
lemma trim_mean (t : (trim S f z).Nonempty) :
    avg (trim S f z) f ≤ avg S f := by
  have s := t.mono trim_sub
  apply le_of_mul_le_mul_left _ (real_size t)
  rw [avg_sum t]
  rcases le_total z (avg S f) with h|h
  · have k := sum_le_sum (s:=trim S f z) fun i hi => (trim_le hi).trans h
    simpa only [sum_const,nsmul_eq_mul] using k
  have k := sum_le_sum_of_subset_of_nonneg (trim_sub (S:=S))
    (f:=fun i => f i - avg S f) (fun i hi ht =>
      sub_nonneg.mpr (h.trans (outside_trim hi ht).le))
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,avg_sum s,sub_self] at k
  exact sub_nonpos.mp k

/-- Pay for the discarded count from the total initial mass. -/
lemma trim_size (s : S.Nonempty) (p : ∀ i, 0 ≤ f i) :
    ((#S:ℝ)-#(trim S f z))*z ≤ (#S:ℝ)*avg S f := by
  have k := sum_le_sum (s:=S \ trim S f z) fun i hi =>
    (outside_trim (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2).le
  rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset trim_sub,
    Nat.cast_sub (card_le_card trim_sub)] at k
  rw [avg_sum s]
  exact k.trans (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun i _ _ => p i))

end

/-! Contraction and selection on a concrete finite set (sec:directions). -/
section
variable (f : FunctionOn F) (S : Finset F)

/-- Mean directional error on a chosen set. -/
def error := avg S (err f)
/-- Expected remaining error after one correction from the same set. -/
def after := avg S (fun i => error (improve f i) S)

/-- Mean directional error is nonnegative. -/
lemma error_nn : 0 ≤ error f S := avg_nn S (err_nn f)

/-- Select a first correction with remaining error at most its average. -/
lemma choose_first (s : S.Nonempty) : ∃ i ∈ S, error (improve f i) S ≤ after f S :=
  exists_le_avg s _

/-- Select a correction controlling both current movement and remaining error. -/
lemma choose_next (s : S.Nonempty) :
    ∃ i ∈ S, err f i + 15*error (improve f i) S ≤ error f S + 15*after f S := by
  have k := exists_le_avg s (fun i => err f i + 15*error (improve f i) S)
  have j : avg S (fun i => err f i + 15*error (improve f i) S) =
      error f S + 15*after f S := by
    unfold after error avg
    simp only [sum_add_distrib,← Finset.mul_sum]
    ring
  rwa [j] at k

/-- Apply the averaged plane contraction to a concrete set of slopes. -/
theorem contract [CharP F 2] (q : Fintype.card F = 2^18) (s : S.Nonempty)
    {t : ℝ} (p : 0 ≤ t) (h : ∀ i ∈ S, err f i ≤ Plane.cutoff-t) :
    after f S * ((#S:ℝ)*t^2) ≤ 17*(error f S*(1-error f S)) := by
  letI : Nonempty S := s.to_subtype
  have k := ordered_contract f (fun i : S => i.val) q Subtype.val_injective p
    (fun i => h _ i.prop)
  rw [Fintype.card_coe,div_mul_eq_mul_div,le_div_iff₀ (real_size s)] at k
  simp only [after,error,avg_eq]
  rw [mul_comm (#S:ℝ),← mul_assoc]
  exact k

end

/-! costdirections.tex, keeping enough directions. Telescope a bound on order statistics (sec:directions). -/
open Real

/-- Lowest index considered in the order statistic argument. -/
def threshold : ℕ := 13107
/-- Numerator of the square root margin for direction selection. -/
def unit : ℝ := 8064/1000
/-- Required margin at a particular sorted index. -/
def step (i : ℕ) := unit / √((i:ℝ)+1)

/-- The margin numerator is positive. -/
lemma unit_pos : 0 < unit := by norm_num [unit]

/-- Each required margin is positive. -/
lemma step_pos (i : ℕ) : 0 < step i := div_pos unit_pos (by positivity)

/-- Control the required margin by an increment of the square root. -/
lemma root_inc (i : ℕ) :
    step i ≤ 2*unit*(√((i:ℝ)+1)-√(i:ℝ)) := by
  have a : (0:ℝ) < (i:ℝ)+1 := by positivity
  have k : 1 ≤ 2*(√((i:ℝ)+1)-√(i:ℝ))*√((i:ℝ)+1) := by
    linarith only [Real.sq_sqrt a.le,Real.sq_sqrt (by positivity : (0:ℝ) ≤ i),
      sq_nonneg (√((i:ℝ)+1)-√(i:ℝ))]
  unfold step
  apply (div_le_iff₀ (Real.sqrt_pos.mpr a)).mpr
  linarith only [mul_le_mul_of_nonneg_left k unit_pos.le]

/-- Sum the square root increments over the ordered tail. -/
lemma telescope (g : ℕ → ℝ) (p : ∀ i, 0 ≤ g i) {n : ℕ}
    (h : threshold ≤ n) (k : ∀ i, threshold ≤ i → i < n → Plane.cutoff-step i ≤ g i) :
    Plane.cutoff*((n:ℝ)-threshold)-2*unit*(√(n:ℝ)-√(threshold:ℝ)) ≤
      ∑ i ∈ range n, g i := by
  induction n, h using Nat.le_induction with
  | base =>
    simp only [sub_self,mul_zero]
    exact sum_nonneg fun i _ => p i
  | succ n h ih =>
    rw [sum_range_succ,Nat.cast_succ]
    linarith only [ih (fun i hi t => k i hi (by omega)),root_inc n,k n h (by omega)]

/-! An order statistic with both enough entries and enough margin (sec:directions). -/

/-- Check the initial numerical inequality for a field of size 262144. -/
lemma initial_constant :
    (262144:ℝ)*(172/1000) <
      Plane.cutoff*(262144-threshold)-2*unit*(√262144-√(threshold:ℝ)) := by
  have p : √262144 ≤ 512 := by rw [sqrt_le_iff]; norm_num
  have q : (114:ℝ) ≤ √(threshold:ℝ) := le_sqrt_of_sq_le (by norm_num [threshold])
  norm_num [threshold] at q
  unfold threshold Plane.cutoff unit
  push_cast
  linarith only [p,q]

/-- Find a sufficiently late order statistic with the required margin. -/
lemma exists_stat (g : ℕ → ℝ) (p : ∀ i, 0 ≤ g i)
    (h : (∑ i ∈ range 262144, g i) < 262144*(172/1000)) :
    ∃ i, threshold ≤ i ∧ i < 262144 ∧ g i ≤ Plane.cutoff-step i := by
  by_contra! e
  have i := telescope g p (n:=262144) (by unfold threshold; omega)
    (fun i hi k => (e i hi k).le)
  push_cast at i
  exact (initial_constant.trans_le i).not_ge h.le

/-- The index count times the squared margin is constant. -/
lemma step_square (i : ℕ) :
    ((i:ℝ)+1)*(step i)^2 = unit^2 := by
  rw [step,div_pow,sq_sqrt (by positivity : (0:ℝ) ≤ (i:ℝ)+1),mul_div_cancel₀ _ (by positivity)]

end MIPStar.GapFormal.ScalePrice.Correction
