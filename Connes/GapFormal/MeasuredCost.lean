import Connes.GapFormal.Mixture

/-! Dinur/paper/costprices.tex, eq:singleweighted and costproduct.tex.
The measured and variation bounds have different total prices. Keep those
constants until the final multiplication by the measured fraction. -/
noncomputable section
namespace MIPStar.GapFormal.Signal
open Connes.Dinur Connes.Dinur.Transfer Connes.Dinur.BridgeJoin Image Real
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1300000

variable {t : Tariff} {r : Rates} {g : ℝ} {a : Price}

/-- Screened one-trial inequality, at the exact common scale of the ledgers (eq:singleweighted). -/
def MeasuredCost (t : Tariff) (g : ℝ) (a : Price) (L D W y : ℝ) : Prop :=
  √(g*y) ≤ √(t.total/100000000*(a.h*L+a.t*D)) + √(t.variation/100000000*W)

/-- Transfer the square roots to the rates of the count argument. The measured loss can omit the
contribution of automatic comparisons on the independent draw (eq:singleweighted). -/
theorem MeasuredCost.pay {L D W y l d : ℝ} (h : MeasuredCost t g a L D W y)
    (pr : t.Prices r g) (hu : t.rho ≤ 1) (hp : 0 < t.total) (ha : 0 ≤ a.h) (ht : 0 ≤ a.t)
    (hy : 0 ≤ y) (hD : 0 ≤ D) (hd : 0 ≤ d) (hl : 0 ≤ l)
    (hw : W ≤ 628/1000*d) (hL : t.rho*L ≤ l) :
    Dues r a l (t.rho*D+(1-t.rho)*d) (y+W) := by
  have hn : 0 ≤ t.rho := by unfold Tariff.rho; positivity
  have hs := sub_nonneg.mpr hu
  refine ⟨t.rho*D,(1-t.rho)*d,y,mul_nonneg hn hD,mul_nonneg hs hd,hy,le_rfl,
    by positivity,?_,?_⟩
  · let b := t.rho/(t.total/100000000)
    have hb : 0 ≤ b := by unfold b; positivity
    have he : b * (g*y) = r.gap*y := by rw [pr.gap]; unfold b; ring
    have hx : b * (t.total/100000000*(a.h*L+a.t*D)) ≤ a.h*l+a.t*(t.rho*D) := by
      have e : b * (t.total/100000000) = t.rho :=
        div_mul_cancel₀ _ (by positivity)
      rw [← mul_assoc,e]
      linarith only [mul_le_mul_of_nonneg_left hL ha]
    have hv : b * (t.variation/100000000*W) ≤ r.b2*((1-t.rho)*d) := by
      calc
        _ ≤ b * (t.variation/100000000*(628/1000*d)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (by positivity)) hb
        _ = (t.rho*(628/1000)*t.variation/t.total)*d := by
          unfold b
          ring
        _ ≤ _ := by
          rw [← mul_assoc r.b2]
          exact mul_le_mul_of_nonneg_right pr.variation hd
    have t' := mul_le_mul_of_nonneg_left h (sqrt_nonneg b)
    rw [mul_add,← sqrt_mul hb,← sqrt_mul hb,← sqrt_mul hb,he] at t'
    exact t'.trans (add_le_add (sqrt_le_sqrt hx) (sqrt_le_sqrt hv))
  · rw [add_sub_cancel_left]
    refine (mul_le_mul_of_nonneg_left hw r.gd).trans ?_
    rw [← mul_assoc,← mul_assoc r.extra,mul_comm r.gap]
    exact mul_le_mul_of_nonneg_right pr.residual hd

variable {X Y A B J : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty X] [Nonempty Y] {G : Game X Y A B} {x : X → Kind} {y : Y → Kind}
  {price : J → Penalty}

/-- Suffices to estimate the measured tests on the common vector (eq:singleweighted). -/
def CommonCost (m : Mixture t G x y) (price : J → Penalty) (g : ℝ) (a : Price) : Prop :=
  ∀ (U V : Type) [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (S : Exposure G price U V), Separate S → MeasuredCost t g a (m.priceLoss S) (m.cost S)
      (m.variance S) (N₂ (m.center S))

/-- All remaining operator estimates can be proved directly on the eleven tests
(eq:singleweighted). -/
theorem CommonCost.localCost [Fintype J] [Nonempty A] [Nonempty B] {m : Mixture t G x y}
    (h : CommonCost m price g a) (pr : t.Prices r g) (hc : separationPrice ∈ Set.range price)
    (hu : t.rho ≤ 1) (hp : 0 < t.total) (ha : 0 ≤ a.h) (ht : 0 ≤ a.t) :
    LocalCost G r a (t.tilt x y) := by
  apply VectorCost.localCost (price := price)
  intro U V _ _ _ _ S sep
  rw [m.mass S,m.split S.D]
  exact (h U V S sep).pay pr hu hp ha ht (sq_nonnegative _) (m.μ.nn fun _ => S.nonneg ..)
    (m.p.nn fun i => m.q.nn fun j => S.nonneg i j)
    (avg_nn G fun _ _ => event_nn _ _ _ _) (m.fluctuation S hc) (m.measured_le S hu)

#print axioms MeasuredCost.pay
#print axioms CommonCost.localCost
end MIPStar.GapFormal.Signal
