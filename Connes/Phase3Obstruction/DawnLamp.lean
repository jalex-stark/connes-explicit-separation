import Connes.Phase3Obstruction.DawnSum

/-! The choice of a first letter only matters for the initial bill.
Every choice gives the same local gap. Choose exact copies of the
reference pairs under the rotations in AtlasReplica. -/
namespace MIPStar.Connes.Phase3Obstruction.Dawn
open Crown Crown.Grid AltPort FiveSharp Weighted Accel ConnesSeven Hinge
open Central (axisTest)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 16000
variable {d : ℕ} {X : CMatrix d} (B : Base d)

def ref : Fin 5 → Fin 5 → UnitaryMatrix d
  | 0,1 => ad 1 B.a
  | 0,2 => ad (B.y*B.y) B.b
  | 0,3 => ad (B.r*(B.y*B.y)) B.b
  | 0,4 => ad (B.r⁻¹*(B.y*B.y)) B.b
  | 1,2 => ad B.y B.a
  | 1,3 => ad (B.r*B.y) B.a
  | 1,4 => ad (B.r⁻¹*B.y) B.a
  | _,_ => B.a

def head (a b : UnitaryMatrix d) : Prefix d := fun i k => a^i.val * ck a b ^ k.val

def main (i j : Fin 5) := gridPrice (head (ref B i j) (B.H j)) (B.H i) (B.H j)
def planar (i j : Fin 5) := gridPrice (flatPrefix (B.H i)) (B.H i) (B.H j)

def priceLamp : Charge d :=
  (1/9180900 : ℝ) •
    ((20:ℝ) • main B 0 1 + (15:ℝ) • (main B 0 2 + main B 0 3 + main B 0 4 +
      main B 1 2 + main B 1 3 + main B 1 4) +
    (37:ℝ) • (planar B 2 3 + planar B 2 4 + planar B 3 4) +
    ((7:ℝ) • axisTest B 0 + (58:ℝ) • axisTest B 1 + (109:ℝ) • axisTest B 2 +
      (128:ℝ) • axisTest B 3 + (147:ℝ) • axisTest B 4))

theorem evalLamp (X : CMatrix d) :
    priceLamp B X = (1/9180900:ℝ)*bill (fun i j => main B i j X) (fun i j => planar B i j X)
      (fun i => axisTest B i X) := by
  simp only [priceLamp,bill,LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul]

theorem axisPos (hp : 0 ≤ X) (i : Fin 5) : 0 ≤ axisTest B i X := probe_pos ((B.H i)^19,1) hp

theorem posLamp (hp : 0 ≤ X) : 0 ≤ priceLamp B X := by
  have u (i j : Fin 5) : 0 ≤ main B i j X := gridPos _ _ _ hp
  have v (i j : Fin 5) : 0 ≤ planar B i j X := gridPos _ _ _ hp
  have p := axisPos B hp
  rw [evalLamp,bill]
  linarith only [u 0 1,u 0 2,u 0 3,u 0 4,u 1 2,u 1 3,u 1 4,
    v 2 3,v 2 4,v 3 4,p 0,p 1,p 2,p 3,p 4]

theorem gapLamp [NeZero d] (hp : 0 ≤ X) (hu : X ≤ 1) :
    Sharp.Gap B.powers (303 * Real.sqrt (priceLamp B X)) X := by
  let v (i j : Fin 5) := main B i j X
  let w (i j : Fin 5) := planar B i j X
  let p (i : Fin 5) := axisTest B i X
  have h : 10/58 * (metric d).dot X (B.lap X) ≤ (metric d).dot (B.lap X) (B.lap X) +
      bill v w p := by
    apply sumAngles (metric d) X (fun i => loss (B.H i) X) v w p
      (fun _ => Skew.nonneg _ X) (axisPos B hp)
    · exact fixed (head (ref B 0 1) (B.H 1)) (B.H 0) (B.H 1) hp hu
    · exact fun i j => mixed (head (ref B i j) (B.H j)) (B.H i) (B.H j) hp hu
    · exact fun i j => flat (B.H i) (B.H j) hp hu
    · intro i
      have h := Positive.drift ((B.H i)^19) hp hu
      change _ ≤ 2*p i at h
      linarith only [Tangent.oneAxis (B.H i) X,h]
  rw [metric_self,Base.markov_powers,(metric d).scale',hs_scale,cost_dot,
    abs_of_pos (by norm_num : (0:ℝ) < 10)] at h
  rw [Sharp.Gap,mul_pow,Real.sq_sqrt (posLamp B hp),evalLamp]
  dsimp only [v,w,p] at h
  linarith only [h]

private theorem witness : ∃ J : Charge d, J = priceLamp B := ⟨_,rfl⟩
def lampCost : Charge d := Classical.choose (witness B)
theorem lampCostEq : lampCost B = priceLamp B := Classical.choose_spec (witness B)
theorem lampCostPos (hp : 0 ≤ X) : 0 ≤ lampCost B X := by rw [lampCostEq];exact posLamp B hp

theorem lampCostGap [NeZero d] (hp : 0 ≤ X) (hu : X ≤ 1) :
    Sharp.Gap B.powers (303 * Real.sqrt (lampCost B X)) X := by
  rw [lampCostEq]
  exact gapLamp B hp hu

#print axioms lampCostGap
end
end MIPStar.Connes.Phase3Obstruction.Dawn
