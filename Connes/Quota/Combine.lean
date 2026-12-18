module

public import Connes.Quota.Spin
public import Connes.Quota.Cap
public import Connes.Remedy.Weak
public import Connes.Remedy.Corner
public import Connes.Remedy.Blend
public import Connes.GyzInterface

@[expose] public section
/-! Blend the two families and pass through the positive half-rank
criterion. The restored gap is g/128 and the perturbation costs b
in the upper energy inequality. -/

namespace MIPStar.Connes.Quota

open ThomGame.Analysis Matrix Remedy
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {m n h l : ℕ} [NeZero h] [NeZero l] [NeZero m]
variable {v : Fin h → UnitaryMatrix m} {R : Fin l → UnitaryMatrix m}
variable {E : Fin n → CMatrix m} {g b : ℝ}

omit [NeZero m] in
theorem half (w : Capped E v g b) (r : Spin E w.D R) :
    HalfGap E (blend v R) (g/128) := by
  intro i X hx he hk
  linarith only [w.test i X hx he hk,r.control i X hx he hk,energy_blend v R X,
    matrixCoordinateEnergy_nonneg v X]

theorem combine (w : Capped E v g (4*b)) (hg : 0 ≤ g)
    (hp : ∀ i, IsStarProjection (E i)) (ho : Pairwise (fun i j => E i * E j = 0))
    (ht : ∑ i, E i = 1) (hr : ∀ i j, Commute (E i) (v j).val) :
    Nonempty (Strong v (g/128) b) := by
  let S : Reset.System E w.D := ⟨hp,ho,ht,w.nonneg,w.bound,fun i => Reset.pool (hp i)⟩
  letI : NeZero (Fintype.card S.sample) := ⟨Fintype.card_pos.ne'⟩
  let r := spin S
  let W := blend v S.tuple
  let P := (half w r).partition (by positivity) hp ho ht
    (fun i => reducing (hr i) (r.reducing i))
  obtain ⟨Q,hne,hsize,_⟩ := MatrixScalarGapPartition.exists_nonzero W P
  have hn : NeZero (Fintype.card (Index h (Fintype.card S.sample))) := ⟨Fintype.card_pos.ne'⟩
  refine ⟨⟨_,hn,W,Q,hne,hsize,?_,?_⟩⟩
  · intro X
    rw [energy_blend]
    exact le_add_of_nonneg_right (matrixCoordinateEnergy_nonneg _ _)
  · intro X hx
    rw [energy_blend]
    exact add_le_add le_rfl ((r.cost X hx).trans w.mass)

end MIPStar.Connes.Quota
