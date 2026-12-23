import Connes.HalfGap.Decoder.Names
import Connes.HalfGap.Decoder.DecodeCoarse
import Connes.HalfGap.Decoder.DecodeModes
import Connes.HalfGap.Decoder.GateSupport
import Connes.HalfGap.Decoder.HalfMismatch
import Connes.HalfGap.Decoder.HarmonicDrift
import Connes.HalfGap.Decoder.PromptSpace
import Connes.HalfGap.Decoder.SchurCompression
import Connes.HalfGap.Decoder.ShiftTriangle
import Connes.HalfGap.Decoder.StackFactors
import Connes.HalfGap.Decoder.WordStep

/-! costdirections.tex. The line mean is the conditional expectation given the intercept. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17.Correction
open scoped ScalePrice.Curve
open MIPStar.GapFormal.Signal (Draw)
open Wire Curve Grove.Decode Finset SumTest
open scoped Classical
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
variable {F A I : Type} [Field F] [Fintype F]
local notation "Pts" => (Draw.uniform (Point F))
local notation "Par" => (Draw.uniform F)
variable (f : Point F → ℝ) (s : F)

/-- Average along the line with a given slope and intercept (sec:directions). -/
def atBase (b : Tail F) := (Par).E fun t => f (run (Fin.cons s b) t)

/-- The directional mean depends only on the intercept (sec:directions). -/
lemma as_base (x : Point F) : along f s x = atBase f s (base s x) := by
  simp only [along,run_shift]
  exact uniform_equiv (Equiv.addLeft (x 0)) (fun t => f (run (name x s) t))

/-- A uniform point gives a uniform intercept at a fixed slope (sec:directions). -/
lemma base_E [CharP F 2] (g : Tail F → ℝ) :
    (Pts).E (fun x => g (base s x)) = (Draw.uniform (Tail F)).E g :=
  Mixing.pullback_mean (fun t : F => probe t) s g

/-- Transfer a function of the conditional mean to intercept coordinates (sec:directions). -/
lemma eval_base [CharP F 2] (g : ℝ → ℝ) :
    (Draw.uniform (Tail F)).E (fun b => g (atBase f s b)) =
    (Pts).E (fun x => g (along f s x)) := by
  simp only [as_base,base_E s (fun b => g (atBase f s b))]

/-- Pairing with a line mean gives the second moment of that mean (sec:directions). -/
lemma project : (Pts).E (fun x => f x*along f s x) =
    (Pts).E (fun x => (along f s x)^2) := by
  rw [← along_E (fun x => f x*along f s x) s]
  refine (Pts).cong fun x => ?_
  rw [along]
  simp only [along_const,Draw.scale']
  rw [pow_two]
  rfl

end MIPStar.GapFormal.Dim17.Correction
end

/-! costdirections.tex. Moments of a conditional average on a slope subset. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17.Correction
open MIPStar.GapFormal.Signal (Draw)
open Wire Curve Grove.Decode Finset SumTest
open scoped Classical
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
variable {F A I : Type} [Field F] [Fintype F]
local notation "Pts" => (Draw.uniform (Point F))
variable [Fintype I] [Nonempty I] (f : Point F → ℝ) (m : I → F)
local notation "Dirs" => (Draw.uniform I)

/-- Average conditional line means over a family of slopes (sec:directions). -/
def mix (x : Point F) := (Dirs).E fun i => along f (m i) x

/-- Variance of the conditional mean at one slope (sec:directions). -/
def lineVar (s : F) := (Pts).E fun x => (along f s x-(Pts).E f)^2

/-- Mean of the conditional variances over the slope family (sec:directions). -/
def spread := (Dirs).E fun i => lineVar f (m i)

/-- The mixture of conditional means has the original mean (sec:directions). -/
lemma mix_E : (Pts).E (mix f m) = (Pts).E f := by
  unfold mix
  rw [Draw.flip]
  simp only [along_E,Draw.const]

/-- Compute the directional variance from the second moment (sec:directions). -/
lemma lineVar_eq (s : F) :
    lineVar f s = (Pts).E (fun x => (along f s x)^2)-((Pts).E f)^2 := by
  have i := dist_moment (Pts) (along f s)
  rw [along_E] at i
  exact i

/-- The centered pairing with the mixture equals mean directional variance (sec:directions). -/
lemma mixed_inner :
    (Pts).E (fun x => f x * mix f m x) - (Pts).E f*(Pts).E (mix f m) = spread f m := by
  rw [mix_E,← pow_two]
  simp only [mix,← Draw.scale]
  rw [Draw.flip]
  simp only [project,spread,lineVar_eq,Draw.sub,Draw.const]

/-- Compute mean directional variance on the slope and intercept space (sec:directions). -/
lemma spread_eq [CharP F 2] :
    Moving.variance (Draw.uniform (I × Tail F)) (fun z => atBase f (m z.1) z.2) =
      spread f m := by
  simp only [Moving.variance,uniform_prod]
  have k (i : I) : (Draw.uniform (Tail F)).E (atBase f (m i)) = (Pts).E f :=
    (eval_base f (m i) id).trans (along_E f _)
  simp only [eval_base f _ (fun t => t^2),k,Draw.const,spread,lineVar_eq,Draw.sub]

end MIPStar.GapFormal.Dim17.Correction
end

/-! costdirections.tex. Mean conditional variance bound by adjointness. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17.Correction
open MIPStar.GapFormal.Signal (Draw)
open Wire Curve Grove.Decode Finset SumTest
open scoped Classical
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
variable {F A I : Type} [Field F] [Fintype F]
local notation "Pts" => (Draw.uniform (Point F))
variable [Fintype I] [Nonempty I] (f : Point F → ℝ) (m : I → F)
local notation "Dirs" => (Draw.uniform I)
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

end MIPStar.GapFormal.Dim17.Correction
end

/-! costdirections.tex. Choose nearest reports with fixed ties in each direction. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17.Correction
open MIPStar.GapFormal.Signal (Draw)
open Wire Curve Grove.Decode Finset SumTest
open scoped Classical
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
variable {F A I : Type} [Field F] [Fintype F]
local notation "Pts" => (Draw.uniform (Point F))
local notation "Par" => (Draw.uniform F)
local notation "δ₀" => Grove.Decode.miss

/-- Field-valued function on points (sec:directions). -/
abbrev FunctionOn (F : Type) := Point F → F
variable (f : FunctionOn F)

/-- Choose a nearest legal report on a given line with fixed ties (sec:directions). -/
def report (w : Line F) := closest (Par) readAt (f ∘ run w)

/-- Replace each value by its nearest line prediction at a given slope (sec:directions). -/
def improve (s : F) (x : Point F) := readAt (x 0) (report f (name x s))

/-- Pointwise mismatch introduced by the directional correction (sec:directions). -/
def lossAt (s : F) (x : Point F) := δ₀ (f x) (improve f s x)

/-- Mean cost of one directional correction (sec:directions). -/
def err (s : F) := (Pts).E (lossAt f s)

/-- Correction cost is nonnegative (sec:directions). -/
lemma err_nn (s : F) : 0 ≤ err f s := (Pts).nn fun _ => miss_nn _ _

/-- Compute the variance of the Boolean correction error (sec:directions). -/
lemma err_var (s : F) : Moving.variance (Pts) (lossAt f s) = err f s*(1-err f s) := by
  have k (x : Point F) : (lossAt f s x)^2 = lossAt f s x := by
    unfold lossAt Grove.Decode.miss
    split <;> norm_num
  simp only [Moving.variance,k,err]
  ring

/-- Express a report's disagreement as one minus its agreement (sec:directions). -/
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

/-- The best report costs at most any bounded-degree candidate (sec:directions). -/
lemma nearest_line (w : Line F) (g : F → F) (h : Degree 13 g) :
    errLine f w ≤ (Par).E fun t => δ₀ (f (run w t)) (g t) := by
  obtain ⟨r,e⟩ := h.letters
  have i : g = fun t => readAt t r := funext fun t => (e t).symm
  rw [i,word_err]
  exact sub_le_sub_left (agrees_le (Par) readAt (f ∘ run w) r) _

end MIPStar.GapFormal.Dim17.Correction
end

/-! costdirections.tex. Parameter translation of the chosen nearest report. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17.Correction
open MIPStar.GapFormal.Signal (Draw)
open Wire Curve Grove.Decode Finset SumTest
open scoped Classical
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
variable {F A I : Type} [Field F] [Fintype F]
local notation "Pts" => (Draw.uniform (Point F))
local notation "Par" => (Draw.uniform F)
local notation "δ₀" => Grove.Decode.miss
variable (f : FunctionOn F) (x : Point F) (s : F)

/-- Evaluate the chosen correction along its line after translation (sec:directions). -/
lemma improve_shift (t : F) :
    improve f s (shift x s t) = readAt (x 0+t) (report f (name x s)) := by
  rw [improve,same_name,run_shift,param]

/-- The corrected function has degree at most fourteen along the chosen slope (sec:directions). -/
lemma improve_degree :
    Degree 13 (fun t => improve f s (shift x s t)) := by
  simp only [improve_shift]
  have k : Degree 13 (fun t => readAt t (report f (name x s))) :=
    ⟨poly (n:=13) (report f (name x s)),poly_degree _,fun _ => rfl⟩
  exact k.compose ((Degree.const 1 (x 0)).add Degree.identity)

/-- The conditional discrepancy equals nearest report error on that line (sec:directions). -/
lemma along_loss : along (lossAt f s) s x = errLine f (name x s) := by
  let w := name x s
  rw [along]
  simp only [lossAt,improve_shift]
  simp only [run_shift]
  exact (uniform_equiv (Equiv.addLeft (x 0)) (fun t => δ₀ (f (run w t))
    (readAt t (report f w)))).trans (word_err f w _)

/-- Compute directional correction cost by averaging the line errors (sec:directions). -/
lemma err_line : err f s = (Pts).E (fun y => errLine f (name y s)) := by
  rw [err,← along_E _ s]
  exact (Pts).cong fun y => along_loss f y s

/-- Mean correction cost over slopes equals uniform line error (sec:directions). -/
lemma err_avg : (Par).E (err f) = (Draw.uniform (Line F)).E (errLine f) := by
  have k := incident (fun (_ : Point F) w => errLine f w)
  simp only [Draw.const] at k
  unfold err
  rw [← k,Draw.flip (Pts) (Par)]
  exact (Par).cong fun t => err_line f t

end MIPStar.GapFormal.Dim17.Correction
end

/-! costdirections.tex. Directional correction on each translated plane. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17.Correction
open MIPStar.GapFormal.Signal (Draw)
open Wire Curve Grove.Decode Finset SumTest
open scoped Classical
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
variable {F A I : Type} [Field F] [Fintype F]
local notation "Par" => (Draw.uniform F)
local notation "δ₀" => Grove.Decode.miss
variable (f : FunctionOn F) (x : Point F) (s : F)

/-- The directional correction minimizes error against every legal translated polynomial
(sec:directions). -/
lemma along_opt (g : F → F) (h : Degree 13 g) :
    along (lossAt f s) s x ≤ (Par).E fun u => δ₀ (f (shift x s u)) (g u) := by
  rw [along_loss]
  have a : Degree 1 (fun t => t+(-x 0)) := Degree.identity.add (Degree.const 1 _)
  have k := nearest_line f (name x s) _ (h.compose a)
  rw [← uniform_equiv (Equiv.addLeft (x 0))] at k
  simpa only [Equiv.coe_addLeft,show ∀ u, x 0+u+(-x 0) = u by intro u; abel,run_shift] using k
variable (r : F)

/-- Read a point function on a plane along two chosen directions (sec:directions). -/
def view : Plane.Grid F := fun u v => f (shift (shift x r v) s u)

omit [Fintype F] in
/-- Exchanging the directions transposes the plane (sec:directions). -/
lemma swapped : Plane.rev (view f x s r) = view f x r s := by
  funext u v
  exact congrArg f (other x r u s v)

/-- The chosen directional correction is rowwise nearest on the plane (sec:directions). -/
lemma nearest : Plane.Nearest 13 (view f x s r) (view (improve f s) x s r) := by
  refine ⟨fun y => improve_degree f (shift x r y) s,?_⟩
  intro k hk y
  exact along_opt f (shift x r y) s _ (hk y)

/-- The transverse correction is nearest after swapping the axes (sec:directions). -/
lemma column :
    Plane.Nearest 13 (Plane.rev (view f x s r)) (view (improve f r) x r s) := by
  rw [swapped]
  exact nearest f x r s

end MIPStar.GapFormal.Dim17.Correction
end

/-! costdirections.tex. Average the plane comparison over arbitrary translations. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17.Correction
open MIPStar.GapFormal.Signal (Draw)
open Wire Curve Grove.Decode Finset SumTest
open scoped Classical
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
variable {F A I : Type} [Field F] [Fintype F]
local notation "Pts" => (Draw.uniform (Point F))
variable (f : FunctionOn F) (s r : F)

/-- Averaging plane discrepancy over translations recovers directional error (sec:directions). -/
lemma view_gap :
    (Pts).E (fun x => Plane.gap (view f x s r) (view (improve f s) x s r)) = err f s :=
  (along_E (along (lossAt f s) s) r).trans (along_E (lossAt f s) s)

/-- Mean plane deviation is the variance of conditional line errors (sec:directions). -/
lemma view_dev : (Pts).E (fun x =>
    Plane.dev (view f x s r) (view (improve f r) x s r) (err f r)) =
    lineVar (lossAt f r) s :=
  along_E (fun x => (along (lossAt f r) s x - err f r)^2) r

/-- Apply the plane comparison to a pair of directional corrections (sec:directions). -/
lemma plane (q : Fintype.card F = 2^18) (x : Point F) {t : ℝ} (p : 0 ≤ t)
    (u : err f r ≤ Plane.cutoff-t) (v : err f s ≤ Plane.cutoff-t) :
    (Plane.gap (view (improve f r) x s r) (view (improve (improve f r) s) x s r) +
    Plane.gap (view (improve f s) x r s) (view (improve (improve f s) r) x r s))*t^2 ≤
      Plane.dev (view f x s r) (view (improve f r) x s r) (err f r) +
      Plane.dev (view f x r s) (view (improve f s) x r s) (err f s) := by
  have k := Plane.contract q (nearest f x s r) (column f x s r)
    (column (improve f r) x r s) (column (improve f s) x s r) p u v
  simp only [swapped] at k
  exact k

end MIPStar.GapFormal.Dim17.Correction
end

/-! costdirections.tex. Average both orders including the diagonal. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17.Correction
open MIPStar.GapFormal.Signal (Draw)
open Wire Curve Grove.Decode Finset SumTest
open scoped Classical
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
variable {F A I : Type} [Field F] [Fintype F]
local notation "Pts" => (Draw.uniform (Point F))

/-- Bound both orders of correction by the directional variances (sec:directions). -/
lemma pair (q : Fintype.card F = 2^18) (f : FunctionOn F) (s r : F)
    {t : ℝ} (p : 0 ≤ t)
    (u : err f r ≤ Plane.cutoff-t) (v : err f s ≤ Plane.cutoff-t) :
    (err (improve f r) s+err (improve f s) r)*t^2 ≤
      lineVar (lossAt f r) s+lineVar (lossAt f s) r := by
  have k := (Pts).mono fun x => plane f s r q x p u v
  rw [Draw.scale',Draw.add,Draw.add,view_gap,view_gap,view_dev,view_dev] at k
  exact k

end MIPStar.GapFormal.Dim17.Correction
end

/-! costdirections.tex, eq:contract. Contraction on injectively indexed directions. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17.Correction
open MIPStar.GapFormal.Signal (Draw)
open Wire Curve Grove.Decode Finset SumTest
open scoped Classical
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
variable {F A I : Type} [Field F] [Fintype F]
local notation "Pts" => (Draw.uniform (Point F))
variable [Fintype I] [Nonempty I] (f : FunctionOn F) (m : I → F)
local notation "Dirs" => (Draw.uniform I)

/-- Average correction error over the indexed directions (eq:contract). -/
def eta := (Dirs).E fun i => err f (m i)

/-- Bound the mean variance of mismatch indicators by the variance at the mean error
(eq:contract). -/
lemma indicator : (Dirs).E (fun i => Moving.variance (Pts) (lossAt f (m i))) ≤
    eta f m*(1-eta f m) := by
  have k := sub_nonneg.mp (variance_pos (Dirs) (fun i => err f (m i)))
  simp only [err_var,show ∀ x : ℝ, x*(1-x) = x-x^2 by intro x; ring,Draw.sub,eta]
  linarith only [k]

/-- One step, including the mean-square improvement from costmean.tex (eq:contract). -/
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

end MIPStar.GapFormal.Dim17.Correction
end

/-! costdirections.tex. Contraction and selection on a concrete finite set. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17.Correction
open MIPStar.GapFormal.Signal (Draw)
open Wire Curve Grove.Decode Finset SumTest
open scoped Classical
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
variable {F A I : Type} [Field F] [Fintype F]
variable (f : FunctionOn F) (S : Finset F)

/-- Mean directional error on a chosen set (sec:directions). -/
def error := avg S (err f)

/-- Expected remaining error after one correction from the same set (sec:directions). -/
def after := avg S (fun i => error (improve f i) S)

/-- Mean directional error is nonnegative (sec:directions). -/
lemma error_nn : 0 ≤ error f S := avg_nn S (err_nn f)

/-- Select a first correction with remaining error at most its average (sec:directions). -/
lemma choose_first (s : S.Nonempty) : ∃ i ∈ S, error (improve f i) S ≤ after f S :=
  exists_le_avg s _

/-- Select a correction controlling both current movement and remaining error (sec:directions). -/
lemma choose_next (s : S.Nonempty) :
    ∃ i ∈ S, err f i + 15*error (improve f i) S ≤ error f S + 15*after f S := by
  have k := exists_le_avg s (fun i => err f i + 15*error (improve f i) S)
  have j : avg S (fun i => err f i + 15*error (improve f i) S) =
      error f S + 15*after f S := by
    unfold after error avg
    simp only [sum_add_distrib,← Finset.mul_sum]
    ring
  rwa [j] at k

/-- Apply the averaged plane contraction to a concrete set of slopes (sec:directions). -/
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

end MIPStar.GapFormal.Dim17.Correction
end

/-! costdirections.tex. Initial and subsequent numerical contraction rates. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17.Correction
open MIPStar.GapFormal.Signal (Draw)
open Wire Curve Grove.Decode Finset SumTest
open scoped Classical
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
variable {F A I : Type} [Field F] [Fintype F]
local notation "Par" => (Draw.uniform F)
variable {e a b : ℝ}
variable (f : FunctionOn F) (S : Finset F)

/-- The expected remaining error is nonnegative (sec:directions). -/
lemma after_nn : 0 ≤ after f S := avg_nn S (fun _ => error_nn _ _)

/-- Make the initial correction while retaining a large set of directions (sec:directions). -/
theorem first_move [CharP F 2] (q : Fintype.card F = 2^18)
    (h : (Par).E (err f) < 172/1000) :
    ∃ (S : Finset F) (s : F), 13108 ≤ #S ∧ err f s ≤ Plane.cutoff ∧
      error (improve f s) S ≤ 373/10000 := by
  obtain ⟨T,t,l,p,w,i,k⟩ := select _ q (err_nn f) h
  have n : T.Nonempty := card_pos.mp (by omega)
  obtain ⟨s,hs,e⟩ := choose_first f T n
  exact ⟨T,s,l,(w s hs).trans (sub_le_self _ p.le),e.trans
    (initial_rate i k (contract f T q n p.le w))⟩

end MIPStar.GapFormal.Dim17.Correction
end

/-! costdirections.tex. Movement and cardinality accounting. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17.Correction
open MIPStar.GapFormal.Signal (Draw)
open Wire Curve Grove.Decode Finset SumTest
open scoped Classical
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
variable {F A I : Type} [Field F] [Fintype F]
local notation "Pts" => (Draw.uniform (Point F))
variable (f g h : FunctionOn F)

/-- Uniform Hamming distance between two point functions (sec:directions). -/
def distance := apart (Pts) f g

/-- Uniform distance satisfies the triangle inequality (sec:directions). -/
lemma distance_tri : distance f h ≤ distance f g + distance g h := by
  unfold distance apart
  rw [← Draw.add]
  exact (Pts).mono fun _ => miss_tri _ _ _

/-- Charge the movement of a single step to its directional error (sec:directions). -/
lemma moving (s : F) : distance f (improve g s) ≤ distance f g + err g s :=
  distance_tri f g (improve g s)

end MIPStar.GapFormal.Dim17.Correction
end

/-! costdirections.tex. Invariant for the choice minimizing the remaining error. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17.Correction
open MIPStar.GapFormal.Signal (Draw)
open Wire Curve Grove.Decode Finset SumTest
open scoped Classical
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
variable {F A I : Type} [Field F] [Fintype F]
local notation "Par" => (Draw.uniform F)

/-- Keep K fixed at the starting size while trimming and correcting (sec:directions). -/
structure Stable (f : FunctionOn F) (K : ℝ) (g : FunctionOn F) (S : Finset F) : Prop where
  initial : 13108 ≤ K
  bound : (#S:ℝ) ≤ K
  kept : reserve K (error g S) ≤ (#S:ℝ)
  moved : distance f g + 6*error g S ≤ 1/2
variable {f g : FunctionOn F} {K : ℝ} {S : Finset F}

/-- A stable pair keeps at least 4456 directions (sec:directions). -/
lemma Stable.count (h : Stable f K g S) : 4456 ≤ #S := by
  exact_mod_cast (reserved h.initial (error_nn g S)).trans h.kept

/-- A stable direction set is nonempty (sec:directions). -/
lemma Stable.nonempty (h : Stable f K g S) : S.Nonempty := by
  have t := h.count
  exact card_pos.mp (by omega)

/-- Trimming at one tenth keeps enough directions for the next reserve (sec:directions). -/
lemma Stable.trimmed (h : Stable f K g S) :
    reserve K (2/5*error g S) ≤ (#(trim S (err g) (1/10)):ℝ) :=
  reserve_next h.kept h.bound (error_nn _ _) (trim_size h.nonempty (err_nn g))

/-- The first correction supplies a stable pair (sec:directions). -/
lemma Stable.start [CharP F 2] (q : Fintype.card F = 2^18) (h : (Par).E (err f) < 172/1000) :
    ∃ (K : ℝ) (g : FunctionOn F) (S : Finset F), Stable f K g S := by
  obtain ⟨T,s,n,i,k⟩ := first_move f q h
  refine ⟨#T,improve f s,T,by exact_mod_cast n,le_rfl,reserve_start (by positivity) k,?_⟩
  change err f s + 6*error (improve f s) T ≤ 1/2
  unfold Plane.cutoff at i
  linarith only [i,k]

end MIPStar.GapFormal.Dim17.Correction
end

/-! costdirections.tex. A simultaneous update of the point function and direction set. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17.Correction
open MIPStar.GapFormal.Signal (Draw)
open Wire Curve Grove.Decode Finset SumTest
open scoped Classical
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
variable {F A I : Type} [Field F] [Fintype F]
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

end MIPStar.GapFormal.Dim17.Correction
end

/-! costdirections.tex. Minimize over finite feasible pairs in place of an infinite iteration. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17.Correction
open MIPStar.GapFormal.Signal (Draw)
open Wire Curve Grove.Decode Finset SumTest
open scoped Classical
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
variable {F A I : Type} [Field F] [Fintype F]
local notation "Par" => (Draw.uniform F)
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

end MIPStar.GapFormal.Dim17.Correction
end
