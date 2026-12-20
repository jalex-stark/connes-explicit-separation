import Connes.Phase3Obstruction.DawnAxis

/-! A one-sided panel. Every prefix depends only on the first
coordinate and the central coordinate. In the last position the
second letter pays only half its order price, by DawnAxis. -/
namespace MIPStar.Connes.Phase3Obstruction.Dawn
open Crown Crown.Grid AltPort FiveSharp Weighted Accel
open Positive (err)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
set_option maxHeartbeats 930000
set_option maxRecDepth 16000
variable {d : ℕ} {X : CMatrix d}

abbrev Prefix (d : ℕ) := F → F → UnitaryMatrix d

def word (x : Prefix d) (y : UnitaryMatrix d) (i j k : F) := x i k * y^j.val
def chart (x : Prefix d) (y : UnitaryMatrix d) (X : CMatrix d) : Array19 (CMatrix d) :=
  fun i j k => act (word x y i j k) X

variable (v : Prefix d) (x y : UnitaryMatrix d)

def forwardTest (i j k n : F) : Test d :=
  (word v y i j k * x^n.val, word v y (i+n) j (k-n*j))

def backwardTest (i j k n : F) : Test d :=
  (word v y i j k * (x^n.val)⁻¹, word v y (i-n) j (k+n*j))

def edge (i j k n : F) := probe (forwardTest v x y i j k n) + probe (backwardTest v x y i j k n)

def gridPrice := avg fun i => avg fun j => avg fun k => avg (edge v x y i j k)
theorem evalGrid (X : CMatrix d) :
    gridPrice v x y X = avg fun i => avg fun j => avg fun k => avg fun n => edge v x y i j k n X := by
  simp only [gridPrice,eval_mean]

theorem gridPos (hp : 0 ≤ X) : 0 ≤ gridPrice v x y X := by
  rw [evalGrid]
  exact mean_pos fun i => mean_pos fun j => mean_pos fun k => mean_pos fun n =>
    add_nonneg (probe_pos _ hp) (probe_pos _ hp)

theorem left (hp : 0 ≤ X) (hu : X ≤ 1) :
    let f := chart v y X
    let u := chart v y (loss x X) - (f-P f)
    (dot3 (metric d)).dot u u ≤ gridPrice v x y X := by
  intro f u
  rw [dot3_eq,evalGrid]
  apply avg_mono
  intro i
  apply avg_mono
  intro j
  apply avg_mono
  intro k
  let p := forwardTest v x y i j k
  let q := backwardTest v x y i j k
  let g := word v y i j k
  have e (n : F) : err X (p n) + err X (q n) =
      (act g (act (x^n.val) X) - f (i+n) j (k-n*j)) +
      (act g (act (x^n.val)⁻¹ X) - f (i-n) j (k+n*j)) := by
    simp only [←act_mul]
    rfl
  have eq : u i j k = (-(1/2):ℝ) • avg (fun n => err X (p n)+err X (q n)) := by
    simp only [e,avg_add,avg_sub,P_shift,P_inv]
    change act g (loss x X) - (act g X - P f i j k) = _
    simp only [loss,cyclic,map_add,map_sub,act_scale,act_avg]
    module
  rw [metric_self,eq]
  exact Tangent.line p q hp hu

theorem right (hp : 0 ≤ X) (hu : X ≤ 1) :
    let f := chart v y X
    let u := chart v y (loss y X) - (f-Q f)
    (dot3 (metric d)).dot u u ≤ 1/2 * price (y^19) 1 X := by
  intro f u
  apply avg_le
  intro i
  apply avg_le
  intro j
  apply avg_le
  intro k
  have e : u i j k = -act (v i k)
      (act (y^j.val) (cyclic y X) - avg (fun n => act (y^n.val) X)) := by
    change chart v y (loss y X) i j k - (f i j k-Q f i j k) = _
    simp only [Q_eval,f,chart,word,act_mul,loss,map_sub,act_avg]
    abel
  rw [metric_self,e,hsNorm_neg,act_norm]
  exact (pow_le_pow_left₀ (hsNorm_nonneg _) (lineY y X j) 2).trans (by
    linarith only [Positive.drift (y^19) hp hu])

#print axioms left
#print axioms right
end
end MIPStar.Connes.Phase3Obstruction.Dawn
