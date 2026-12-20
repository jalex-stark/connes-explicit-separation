import Connes.GapFormal.PriceIdentity

/-! Dinur/paper/costdirect.tex eq:directS and costrest.tex eq:inspect.
The remaining game argument can use just the concrete unnormalized
costs, a finite family of prices and the independent midpoint. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Menu
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.Transfer Finset
open Connes.Dinur.BridgeJoin
open Matrix
open scoped MatrixOrder Kronecker
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

variable {X D ι κ J : Type} [Fintype X] [Nonempty X] [Fintype D]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {m : Menu X} {V : X → X → D → D → Bool} {s : X → Style} {q : ℝ}
  {price : J → Penalty} {hq : 0 ≤ q} (S : Exposure (m.game V q hq) price ι κ)

/-- Unnormalized direct estimate on the projected vectors (eq:directS). -/
def Estimate (m : Menu X) (V : X → X → D → D → Bool) (hq : 0 ≤ q)
    (price : J → Penalty) (r : Rates) (p : Price) : Prop :=
  ∀ (U K : Type) [Fintype U] [Fintype K] [DecidableEq U] [DecidableEq K]
    (S : Exposure (m.game V q hq) price U K), Separate S →
    r.gap*(N₂ (center S)+spread S) ≤
      p.h*(q*m.activeLoss (Signal.loss S)) + p.t*m.integrate q (fun z => S.D z.1 z.2)

variable {r : Rates} {p : Price}

/-- Convert the vector estimate into the signed one-coordinate cost inequality (eq:directS). -/
theorem Estimate.unit [Nonempty D] [Fintype J] (e : m.Estimate V hq price r p)
    (v : m.Valid) (h : m.Typed s) (hp : 0 < q) :
    UnitCost (m.game V q hq) (charge (m.physical V) m.active q r p (m.tilt s q)) p.t := by
  intro U K _ _ _ _ ψ M N f g hf hg hM hN
  let H := m.game V q hq
  obtain ⟨L⟩ := refinement price M f (leftLaw H) (left_nn H)
    (fun _ => posterior_total _) hf hM
  obtain ⟨R⟩ := refinement price N g (rightLaw H) (right_nn H)
    (fun _ => posterior_total _) hg hN
  let S := expose L R ψ
  have hL (x y) : Signal.loss S x y =
      ∑ u, ∑ w, if V x y u w then 0 else BridgeJoin.pair ψ (f x u) (g y w) := by
    have inv (b : Bool) (x : ℝ) : (if !b then x else 0) = (if b then 0 else x) := by
      cases b <;> rfl
    change event ((expose L R ψ).z x y) (L.P x).toProjectors (R.P y).toProjectors
      (reject H x y) = _
    simp only [event,reject,expose_law,inv]
    try rfl
  have hz (x y) : ∑ u, ∑ w, BridgeJoin.pair ψ (f x u) (g y w) = N₂ (S.z x y) := by
    simp only [← BridgeJoin.pair_sum_r,← BridgeJoin.pair_sum_l,hM,hN]
    change _ = N₂ ((L.V x ⊗ₖ R.V y) *ᵥ ψ)
    rw [sq_factor,L.exact_gram,R.exact_gram]
  have hD : m.integrate q (fun z => S.D z.1 z.2) =
      W.U q*(leftCost H ψ M N + rightCost H ψ M N) := by
    rw [avg_eq (V:=V) (hq:=hq) S.D]
    exact congrArg _ (expose_cost L R ψ)
  have he := e _ _ S (separate L R ψ)
  rw [hD] at he
  apply le_of_mul_le_mul_left _ (W.U_pos hq)
  unfold value
  rw [m.price_eq V s r p hq hp (fun x y u w => BridgeJoin.pair ψ (f x u) (g y w))]
  simp only [hz,← hL]
  rw [independent_mass S h v hp,sub_le_iff_le_add]
  exact he.trans_eq (by unfold H; ring)

open SecantRun

/-- The fresh game and the two changes of measure are constructed explicitly (eq:directS). -/
def inspected [Nonempty D] [Fintype J] (v : m.Valid) (h : m.Typed s) (i : Fin 3)
    (e : m.Estimate V (rowSigns i).1.le price (rates i) (prices i)) :
    Inspected (m.physical V) m.active (cuts i) (rates i) (prices i) where
  H := m.game V (cuts i).q (rowSigns i).1.le
  U := W.U (cuts i).q
  w := m.tilt s (cuts i).q
  skip := m.skipLaw V (rowSigns i).1.le
  positive x y := mul_nonneg
    (Coin.skip_pos (rowSigns i).1 (m.active.bounds x y)).le (W.mid_nn (rowSigns i).1 ..)
  normalized := h.mean v (rowSigns i).1 V
  variance := h.row v V i
  cost := e.unit v h (rowSigns i).1

#print axioms Estimate.unit
#print axioms inspected
end MIPStar.GapFormal.ScalePrice.Menu
