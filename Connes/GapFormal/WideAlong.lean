import Connes.GapFormal.WideBest

/-! costdirections.tex. Reparameterization within a raw direction. -/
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

variable (f : FunctionOn F) (x s : V F)

/-- Read the corrected value after a parameter translation (sec:directions). -/
lemma improve_shift (a : s ≠ 0) (t : F) :
    improve f s (shift x s t) = readAt (param s x+t) (report f (name x s)) := by
  rw [improve,if_neg a,same_name a,param_shift a]

/-- The correction has degree at most 459 on the chosen direction (sec:directions). -/
lemma improve_degree :
    Degree 459 (fun t : F => improve f s (shift x s t)) := by
  by_cases a : s = 0
  · simp only [a,shift,smul_zero,add_zero]
    exact Degree.const _ _
  simp only [improve_shift f x s a]
  have k : Degree 459 (fun t => readAt t (report f (name x s))) :=
    ⟨poly (n:=459) (report f (name x s)),poly_degree _,fun _ => rfl⟩
  exact k.compose ((Degree.const 1 (param s x)).add Degree.identity)

/-- The line average of correction error equals the optimal line error (sec:directions). -/
lemma along_loss (a : s ≠ 0) : along (lossAt f s) s x = errLine f (name x s) := by
  let w := name x s
  rw [along]
  simp only [lossAt,improve_shift f x s a]
  simp only [run_shift x s]
  rw [errLine,best,← word_err]
  conv_rhs => rw [← uniform_equiv (Equiv.addLeft (param s x))]
  simp only [Equiv.coe_addLeft,report]

/-- The directional correction minimizes error on each translated line (sec:directions). -/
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

/-- The average directional error is at most the uniform line error (sec:directions). -/
lemma err_avg : (Pts).E (err f) ≤ (Lns).E (errLine f) := by
  rw [uniform_prod,Draw.flip (Pts) (Pts) (fun x s => errLine f (x,s))]
  refine (Pts).mono fun s => ?_
  rw [err,← along_E (lossAt f s) s]
  refine (Pts).mono fun x => ?_
  have k := along_opt f x s (fun t => readAt t (report f (x,s)))
    ⟨poly (n:=459) (report f (x,s)),poly_degree _,fun _ => rfl⟩
  exact k.trans_eq (word_err f (x,s) _)

#print axioms improve_degree
#print axioms err_avg
end MIPStar.GapFormal.ScalePrice.Wide
