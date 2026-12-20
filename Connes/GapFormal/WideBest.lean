import Connes.GapFormal.WideLine

/-! costdirections.tex. Nearest polynomial at each affine line, with fixed ties. -/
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


/-- The raw point space with 153 field coordinates (sec:directions). -/
abbrev V (F : Type) := Fin 153 → F
/-- Coefficient vectors for degree at most 459 (sec:directions). -/
abbrev Answer (F : Type) := Fin (459+1) → F
/-- Scalar functions on the raw point space (sec:directions). -/
abbrev FunctionOn (F : Type) := V F → F

local notation "Pts" => (Draw.uniform (V F))
local notation "Lns" => (Draw.uniform (V F × V F))
local notation "Dirs" => (Draw.uniform (V F × F))

/-- Evaluate a raw polynomial answer (sec:directions). -/
def readAt (t : F) : Answer F → F := evalAt (n:=459) t

/-- Average a scalar function along the given direction (sec:directions). -/
def along (f : V F → ℝ) (s : V F) (x : V F) := (Par).E fun t => f (shift x s t)

/-- Averaging along a direction preserves the uniform point mean (sec:directions). -/
lemma along_E (f : V F → ℝ) (s : V F) : (Pts).E (along f s) = (Pts).E f := by
  have d (t : F) : (Pts).E (fun x => f (shift x s t)) = (Pts).E f :=
    uniform_equiv (Equiv.addRight (t • s)) f
  unfold along
  rw [Draw.flip]
  simp only [d,Draw.const]

/-- Choose a parameter from a nonzero coordinate with zero as default (sec:directions). -/
def param (s x : V F) :=
  if h : ∃ i, s i ≠ 0 then x h.choose / s h.choose else 0

omit [Fintype F] in
/-- For a nonzero direction translation adds the corresponding parameter (sec:directions). -/
lemma param_shift {s : V F} (a : s ≠ 0) (x : V F) (t : F) :
    param s (shift x s t) = param s x+t := by
  have h : ∃ i, s i ≠ 0 := by
    by_contra! k
    exact a (funext k)
  simp only [param,dif_pos h,shift,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_div,
    mul_div_cancel_right₀ _ h.choose_spec]

/-- Choose a line name through the point in the given direction (sec:directions). -/
def name (x s : V F) := (x-param s x • s,s)
omit [Fintype F] in
/-- Express translation by a change of the chosen parameter (sec:directions). -/
lemma run_shift (x s : V F) (t : F) :
    shift x s t = run (name x s) (param s x+t) := by
  simp only [shift,run,name,add_smul]
  abel

omit [Fintype F] in
/-- Translation along one direction preserves the chosen line name (sec:directions). -/
lemma same_name {s : V F} (a : s ≠ 0) (x : V F) (t : F) :
    name (shift x s t) s = name x s := by
  rw [name,param_shift a,add_smul,shift,name]
  congr 1
  abel

variable (f : FunctionOn F)
/-- Error of the closest degree 459 answer on a line (sec:directions). -/
def errLine (w : V F × V F) := 1-best (Par) readAt (f ∘ run w)
/-- Choose one closest answer with fixed ties (sec:directions). -/
def report (w : V F × V F) := closest (Par) readAt (f ∘ run w)
/-- Correct using the canonical line and leave zero directions unchanged (sec:directions). -/
def improve (s x : V F) :=
  if s = 0 then f x else readAt (param s x) (report f (name x s))
/-- Pointwise cost of a raw directional correction (sec:directions). -/
def lossAt (s : V F) (x : V F) := δ₀ (f x) (improve f s x)
/-- Mean error of one raw direction (sec:directions). -/
def err (s : V F) := (Pts).E (lossAt f s)

/-- The directional error is nonnegative (sec:directions). -/
lemma err_nn (s : V F) : 0 ≤ err f s := (Pts).nn fun _ => miss_nn _ _
/-- The directional error is at most one (sec:directions). -/
lemma err_cap (s : V F) : err f s ≤ 1 :=
  ((Pts).mono (fun x => miss_cap (f x) (improve f s x))).trans ((Pts).const 1).le

/-- Compute the variance of the indicator of a change (sec:directions). -/
lemma err_var (s : V F) : Moving.variance (Pts) (lossAt f s) = err f s*(1-err f s) := by
  have k (x : V F) : (lossAt f s x)^2 = lossAt f s x := by
    unfold lossAt Grove.Decode.miss
    split <;> norm_num
  simp only [Moving.variance,k,err]
  ring

/-- Express disagreement with a report by its agreement rate (sec:directions). -/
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

/-- Compare the nearest answer to any degree 459 candidate (sec:directions). -/
lemma nearest_line (w : V F × V F) (g : F → F) (h : Degree 459 g) :
    errLine f w ≤ (Par).E fun t => δ₀ (f (run w t)) (g t) := by
  obtain ⟨r,e⟩ := h.letters
  have i : g = fun t => readAt t r := funext fun t => (e t).symm
  rw [i,word_err]
  exact sub_le_sub_left (agrees_le (Par) readAt (f ∘ run w) r) _

#print axioms err_var
#print axioms nearest_line

end MIPStar.GapFormal.ScalePrice.Wide
