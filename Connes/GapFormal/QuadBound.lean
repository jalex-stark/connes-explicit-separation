import Connes.GapFormal.QuadMean

/-! costpower.tex eq:quadratic. Finite value bound for an arbitrary screen and refresh. -/
noncomputable section
namespace MIPStar.GapFormal.Power
open Signal ScalePrice.Channel Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {D T O H X Y A B I J L R : Type}
variable
  [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] [Fintype D] [DecidableEq D]
  [Fintype A] [Fintype B]
  {G : Game X Y A B} {x : I → D → X} {y : J → D → Y}
local notation "UI" => Draw.uniform I
local notation "UJ" => Draw.uniform J

variable [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [Fintype L] [Fintype R]
  [Fintype T] [Fintype O] [Fintype H] [Nonempty A] [Nonempty B]
  {δ r c v : ℝ} (W : Screen H D T O c)


/-- Direct linear certificate for an upper bound v, with no normalized postselected state and no
assumption on the probability of passing (eq:quadratic). -/
theorem bound (a : ∀ h, Refill (W.see h) (W.rest h) x L)
    (b : ∀ h, Refill (W.see h) (W.rest h) y R)
    (g : Free G) (cmp : Comparison G) (ht : G.total ≠ 0) (hq : G.qValue ≤ 1-δ)
    (hd : 0 ≤ δ) (hr : 0 < r) (hu : r ≤ 1) (hc : 0 ≤ c) (hv : 0 ≤ v)
    (cert : ((1-r)*c + 2*r)*(1-v) ≤ Fintype.card O * (r*(1-r)*δ) * v) :
    (game G x y).qValue ≤ v := by
  apply Game.qValue_le _ hv
  intro ι κ _ _ _ _ S
  have e := averaged S W a b g cmp ht hq hd hr hu
  let P := W.μ.E fun i => sample S G x y (hit (W.see i))
  have l : (game G x y).winProb S.corr ≤ P :=
    (W.μ.const _).symm.le.trans (W.μ.mono fun i => pass_le S G x y (W.see i))
  refine l.trans ?_
  have r' := sub_nonneg.mpr hu
  have pos : 0 < Fintype.card O * (r*(1-r)*δ) + ((1-r)*c + 2*r) := by positivity
  apply le_of_mul_le_mul_left _ pos
  dsimp only [P]
  dsimp only at e
  linarith only [cert,e]

#print axioms bound
end MIPStar.GapFormal.Power
