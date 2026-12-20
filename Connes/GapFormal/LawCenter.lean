import Connes.GapFormal.LawWeak

/-! correl.tex, sec:correl. Separate the mean term from the centered covariance. -/
noncomputable section
namespace MIPStar.GapFormal.Law
open Finset
open scoped Classical
set_option maxHeartbeats 1000000
variable {X Y A B U V C D : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    {G : Game X Y A B} {ρ : ℝ}


/-- Mean of the left observable under the joint question law (sec:correl). -/
def L (G : Game X Y A B) (f : X → ℝ) := avg G (fun x _ => f x)
/-- Mean of the right observable under the joint question law (sec:correl). -/
def R (G : Game X Y A B) (g : Y → ℝ) := avg G (fun _ y => g y)

/-- Expand the product of the centered observables (sec:correl). -/
lemma cross (ht : G.total ≠ 0) (f : X → ℝ) (g : Y → ℝ) :
    avg G (fun x y => (f x - L G f)*(g y - R G g)) =
      avg G (fun x y => f x*g y) - L G f * R G g := by
  have e (x y) : (f x - L G f)*(g y - R G g) =
      f x*g y - L G f*g y - R G g*f x + L G f*R G g := by ring
  simp_rw [e]
  rw [avg_add,avg_sub,avg_sub,avg_scale G (L G f),avg_scale G (R G g),avg_const G ht]
  unfold L R
  ring

/-- Apply the correlation bound to the centered parts and retain the mean terms (sec:correl). -/
lemma separate (mc : Correlation G ρ) (hr : 0 ≤ ρ) (ht : G.total ≠ 0)
    (f : X → ℝ) (g : Y → ℝ) :
    2 * avg G (fun x y => f x*g y) ≤
      ρ * (avg G (fun x _ => f x^2) + avg G (fun _ y => g y^2)) +
      (2 * (L G f * R G g) - ρ * ((L G f)^2 + (R G g)^2)) := by
  have k := cov_weak mc hr (fun x => f x-L G f) (fun y => g y-R G g)
    (centered G ht (fun x _ => f x)) (centered G ht (fun _ y => g y))
  rw [cross ht] at k
  unfold L R at k ⊢
  rw [center_sq G ht (fun x _ => f x),center_sq G ht (fun _ y => g y)] at k
  linarith only [k]

#print axioms cross
#print axioms separate
end MIPStar.GapFormal.Law
