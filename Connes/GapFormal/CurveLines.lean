import Connes.GapFormal.ProbeFamily
import Connes.GapFormal.ReportRoots

/-! Dinur/paper/costdirections.tex sec:directions. Parametrize each
line by its first coordinate, and record its slope and 17 intercepts. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Curve
open Signal Wire Connes.Dinur BridgeFourier Finset Module
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]

/-- Seventeen transverse line coordinates (sec:directions). -/
abbrev Tail (F : Type) := Fin 17 → F
/-- Linear change of coordinates on the point space (sec:directions). -/
abbrev Chart (F : Type) [Field F] := Point F ≃ₗ[F] Point F

/-- Curve direction with coordinates one through the seventeenth power (sec:directions). -/
def direction (s : F) : Point F := fun i => s^i.val

/-- The first direction coordinate is one (sec:directions). -/
lemma start (s : F) : direction s 0 = 1 := by simp [direction]

/-- Subtract the slope direction to recover the seventeen intercept coordinates (sec:directions). -/
def base (s : F) : Point F →ₗ[F] Tail F where
  toFun x := fun i => x i.succ - x 0 * direction s i.succ
  map_add' x y := by funext i; simp only [Pi.add_apply,add_mul]; ring
  map_smul' c x := by
    funext i
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul]
    ring

/-- Name the line through a point at a chosen direction parameter (sec:directions). -/
def name (x : Point F) (s : F) : Line F := Fin.cons s (base s x)
/-- Evaluate the named line using its first coordinate as parameter (sec:directions). -/
def run (w : Line F) (t : F) : Point F := Fin.cons 0 (Fin.tail w) + t • direction (w 0)

/-- The first coordinate of a line point equals the parameter (sec:directions). -/
lemma param (w : Line F) (t : F) : run w t 0 = t := by
  simp [run,start]

/-- Each tail coordinate is the intercept plus its slope contribution (sec:directions). -/
lemma tail (w : Line F) (t : F) (i : Fin 17) :
    run w t i.succ = w i.succ+t*direction (w 0) i.succ := by
  simp [run,Fin.tail]

/-- Renaming a point on the line recovers the same line (sec:directions). -/
lemma point_line (w : Line F) (t : F) : name (run w t) (w 0) = w := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [name]
  · simp [name,base,param,tail]

/-- Evaluating the named line at the original first coordinate recovers the point
(sec:directions). -/
lemma line_point (x : Point F) (s : F) : run (name x s) (x 0) = x := by
  funext i
  refine Fin.cases (param _ _) (fun j => ?_) i
  simp [tail,name,base]

/-- The line name stores the slope in the first coordinate (sec:directions). -/
lemma slope (x : Point F) (s : F) : name x s 0 = s := Fin.cons_zero ..

/-- The intercept map kills the direction vector (sec:directions). -/
lemma direction_mem (s : F) : base s (direction s) = 0 := by
  funext i
  simp [base,start]

/-- Every intercept vector occurs at the fixed slope (sec:directions). -/
lemma base_onto (s : F) : Function.Surjective (base s) := by
  intro u
  exact ⟨Fin.cons 0 u, by ext i; simp [base]⟩

/-- Uniform point and slope are equivalent to uniform line and parameter (sec:directions). -/
def coordinates (c : Chart F) : Point F × F ≃ Line F × F where
  toFun z := (name (c z.1) z.2,c z.1 0)
  invFun z := (c.symm (run z.1 z.2),z.1 0)
  left_inv z := by simp only [line_point,slope,c.symm_apply_apply]
  right_inv z := by simp only [c.apply_symm_apply,point_line,param]

variable [Fintype F]
/-- Uniform choice of a curve direction through a point in chart coordinates (sec:directions). -/
def through (c : Chart F) (x : Point F) : Draw (Line F) :=
  (Draw.uniform F).map (name (c x))

/-- Exchange sampling a point and incident line for a line and uniform line parameter
(sec:directions). -/
theorem through_E (c : Chart F) (g : Point F → Line F → ℝ) :
    (Draw.uniform (Point F)).E (fun x => (through c x).E fun w => g x w) =
    (Draw.uniform (Line F)).E fun w =>
      (Draw.uniform F).E fun t => g (c.symm (run w t)) w := by
  have h := uniform_equiv (coordinates c) (fun z => g (c.symm (run z.1 z.2)) z.1)
  simpa only [uniform_prod,coordinates,Equiv.coe_fn_mk,line_point,c.symm_apply_apply,
    through,Draw.map_E] using h

#print axioms coordinates
#print axioms through_E
end MIPStar.GapFormal.ScalePrice.Curve
