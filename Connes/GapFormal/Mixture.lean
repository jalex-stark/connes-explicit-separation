import Connes.GapFormal.Center
import Connes.GapFormal.VectorCost
import Connes.GapFormal.Likelihood

/-! Dinur/paper/costexpose.tex and costprices.tex. The varying vector is
removed using the independent component of the *actual* slot distribution. -/
noncomputable section
namespace MIPStar.GapFormal.Signal
open Connes.Dinur Connes.Dinur.BridgeJoin Image Finset
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1200000

variable {X Y A B J ι κ : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty X] [Nonempty Y] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {G : Game X Y A B} {t : Tariff} {x : X → Kind} {y : Y → Kind} {price : J → Penalty}

/-- The measured distribution and the two independent marginals after forgetting the format
sampler and orientation. A hidden format tag is unnecessary (sec:expose). -/
structure Mixture (t : Tariff) (G : Game X Y A B) (x : X → Kind) (y : Y → Kind) where
  μ : Draw (X × Y)
  p : Draw X
  q : Draw Y
  split : ∀ f, avg G f = t.rho * μ.E (fun z => f z.1 z.2) +
    (1-t.rho) * p.E (fun i => q.E (f i))
  left : ∀ f, avg G (fun i _ => t.density (x i) * f i) = p.E f
  right : ∀ f, avg G (fun _ j => t.density (y j) * f j) = q.E f

namespace Mixture
variable (m : Mixture t G x y) (S : Exposure G price ι κ)

/-- Common center of the two independent prompt means (sec:expose). -/
def center := m.p.center m.q S.u S.v
/-- Average squared displacement from that common center (sec:expose). -/
def variance := m.p.variation m.q S.u S.v (m.center S)
/-- Mean entropy charge under an independent pair of prompts (sec:expose). -/
def ind := m.p.E (fun i => m.q.E (S.D i))
/-- Mean entropy charge on the measured branch (sec:expose). -/
def cost := m.μ.E (fun z => S.D z.1 z.2)
/-- Mean comparison loss on the measured branch (sec:expose). -/
def priceLoss := m.μ.E (fun z => loss S z.1 z.2)

/-- The independent charge controls variation about the common center with factor 0.628
(sec:expose). -/
theorem fluctuation (h : separationPrice ∈ Set.range price) :
    m.variance S ≤ 628/1000 * m.ind S := by
  have e := (m.p.independent m.q S.u S.v).trans
    (m.p.mono fun i => m.q.mono fun j => S.separation h i j)
  simp only [m.q.scale,m.p.scale] at e
  unfold variance center ind
  linarith only [e]

/-- The change of marginal acts on the original pair, before taking the mean (sec:expose). -/
theorem mass : avg G (fun i j => t.tilt x y i j * N₂ (S.z i j)) =
    N₂ (m.center S) + m.variance S := by
  have u : avg G (fun i j => t.density (x i) * N₂ (S.z i j)) =
      m.p.E (fun i => N₂ (S.u i)) := by
    rw [← m.left,← reaverage_right G (fun i j => t.density (x i) * N₂ (S.z i j))]
    congr 1
    funext i j
    rw [S.norm_u,Finset.mul_sum]
    exact sum_congr rfl fun k _ => mul_left_comm ..
  have v : avg G (fun i j => t.density (y j) * N₂ (S.z i j)) =
      m.q.E (fun j => N₂ (S.v j)) := by
    rw [← m.right,← reaverage_left G (fun i j => t.density (y j) * N₂ (S.z i j))]
    congr 1
    funext i j
    rw [S.norm_v,Finset.mul_sum]
    exact sum_congr rfl fun k _ => mul_left_comm ..
  simp only [Tariff.tilt,add_mul,mul_assoc,avg_add,avg_scale,u,v,variance,center,Draw.center_eq]
  ring

/-- Bound measured loss times its mixture weight by the total loss (sec:expose). -/
lemma measured_le (h : t.rho ≤ 1) :
    t.rho * m.priceLoss S ≤ avg G (loss S) := by
  rw [m.split]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h) (m.p.nn fun i =>
    m.q.nn fun j => event_nn _ _ _ _))

#print axioms fluctuation
#print axioms mass
#print axioms measured_le
end Mixture
end MIPStar.GapFormal.Signal
