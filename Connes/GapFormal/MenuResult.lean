import Connes.GapFormal.MenuTable
import Connes.GapFormal.Exterior

/-! Dinur/paper/costrest.tex and costreuse.tex. The observable density
at one uninspected coordinate gives the exact mean square at the independent
center. No role is adjoined to the argument of a player's measurement (sec:inspect). -/
noncomputable section

namespace MIPStar.GapFormal.ScalePrice.Menu

section
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.Transfer Finset
open Connes.Dinur.BridgeJoin (pair)
open scoped MatrixOrder Kronecker
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

variable {X D ι κ J : Type} [Fintype X] [Nonempty X] [Fintype D]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {m : Menu X} {V : X → X → D → D → Bool} {s : X → Style} {q : ℝ}
  {price : J → Penalty} {hq : 0 ≤ q} (S : Exposure (m.game V q hq) price ι κ)

/-- The independent midpoint is unconditional, across addresses and formats. -/
def center := m.ν.center m.ν S.u S.v
/-- Mean squared variation of the two vector families around their common center. -/
def spread := m.ν.variation m.ν S.u S.v (center S)

omit [Nonempty X] [Fintype D] in
/-- Recover the raw integral by restoring the game total. -/
lemma avg_eq (f : X → X → ℝ) :
    m.integrate q (fun z => f z.1 z.2) =
      W.U q * avg (m.game V q hq) f := by
  rw [avg_game,mul_div_cancel₀ _ (W.U_pos hq).ne']

/-- The left density recovers the independent left second moment. -/
lemma mass_left (h : m.Typed s) (v : m.Valid) (hp : 0 < q) :
    m.integrate q (fun z => W.d q (s z.1)*N₂ (S.z z.1 z.2)) =
    m.ν.E (fun x => N₂ (S.u x)) := by
  rw [← h.left v hp (fun x => N₂ (S.u x))]
  rw [avg_eq (hq:=hq) (V:=V) (fun x y => W.d q (s x)*N₂ (S.z x y)),
    avg_eq (hq:=hq) (V:=V) (fun x _ => W.d q (s x)*N₂ (S.u x)),
    ← reaverage_right (m.game V q hq) (fun x y => W.d q (s x)*N₂ (S.z x y))]
  congr 2
  funext x y
  rw [S.norm_u,Finset.mul_sum]
  exact sum_congr rfl fun j _ => mul_left_comm ..

/-- The right density recovers the independent right second moment. -/
lemma mass_right (h : m.Typed s) (v : m.Valid) (hp : 0 < q) :
    m.integrate q (fun z => W.d q (s z.2)*N₂ (S.z z.1 z.2)) =
    m.ν.E (fun y => N₂ (S.v y)) := by
  rw [← h.right v hp (fun y => N₂ (S.v y))]
  rw [avg_eq (hq:=hq) (V:=V) (fun x y => W.d q (s y)*N₂ (S.z x y)),
    avg_eq (hq:=hq) (V:=V) (fun _ y => W.d q (s y)*N₂ (S.v y)),
    ← reaverage_left (m.game V q hq) (fun x y => W.d q (s y)*N₂ (S.z x y))]
  congr 2
  funext x y
  rw [S.norm_v,Finset.mul_sum]
  exact sum_congr rfl fun j _ => mul_left_comm ..

/-- Express the weighted joint mass as center energy plus variation. -/
theorem independent_mass (h : m.Typed s) (v : m.Valid) (hp : 0 < q) :
    m.integrate q (fun z => W.mid q (s z.1) (s z.2)*N₂ (S.z z.1 z.2)) =
      N₂ (center S) + spread S := by
  have hl := mass_left S h v hp
  have hr := mass_right S h v hp
  rw [spread,center,Draw.center_eq]
  unfold integrate at *
  simp only [W.mid,div_mul_eq_mul_div,← mul_div_assoc,add_mul,mul_add,← sum_div,
    sum_add_distrib,hl,hr]

/-- Bound common variation by 0.628 times the independently sampled charge. -/
theorem separation (hc : separationPrice ∈ Set.range price) :
    spread S ≤ 628/1000 * m.independent.E (fun z => S.D z.1 z.2) := by
  have e := (m.ν.independent m.ν S.u S.v).trans
    (m.ν.mono fun x => m.ν.mono fun y => S.separation hc x y)
  simp only [Draw.scale] at e
  rw [independent,Draw.product_E,spread,center]
  linarith only [e]

end

/-! Dinur/paper/costrest.tex eq:inspect. Rewrite the signed price as the
shifted mean square minus the actual losses on the five active tests. -/
section
open Signal Connes.Dinur Connes.Dinur.Transfer Finset
set_option maxHeartbeats 1100000

variable {X D : Type} [Fintype X] [Fintype D] (m : Menu X)
  (V : X → X → D → D → Bool) (s : X → Style) {q : ℝ} (r : Rates) (p : Price)

/-- Active losses have unnormalized role weights. -/
def activeLoss (f : X → X → ℝ) := ∑ z : X × X, m.act z * f z.1 z.2

/-- Expand the active rejection mass into the five measured role losses. -/
theorem activeLoss_eq (f : X → X → ℝ) :
    let l := fun z : X × X => f z.1 z.2
    m.activeLoss f =
      W.P*(fair m.P).E l + W.J*(fair m.J).E l + W.A*(fair m.A).E l +
        W.C*(fair m.C).E l + W.B*(fair m.B).E l := by
  simp only [activeLoss,act,Draw.E,add_mul,mul_assoc,sum_add_distrib,Finset.mul_sum]

omit [Fintype D] in
/-- At each visible outcome subtract the active failure price from the tilted gap payment. -/
lemma price_at (hp : 0 < q) (z : X × X) (u v : D) :
    m.raw q z * charge (m.physical V) m.active q r p (m.tilt s q) z.1 z.2 u v =
      r.gap*(m.raw q z*W.mid q (s z.1) (s z.2)) -
        p.h*(q*m.act z)*(if V z.1 z.2 u v then 0 else 1) := by
  have h : m.probSkip q z ≠ 0 := (Coin.skip_pos hp (m.active.bounds z.1 z.2)).ne'
  rw [← m.after_skip q z,charge,mul_assoc]
  change m.raw 1 z * (m.probSkip q z * ((_ -
    p.h*((if V z.1 z.2 u v then 0 else m.active.prob z.1 z.2)*q))/m.probSkip q z)) = _
  rw [mul_div_cancel₀ _ h,← m.activated z]
  unfold tilt
  split <;> ring

/-- The weighted law of the price is exact on every real answer table, without a normalization
condition or a positivity assumption. -/
theorem price_eq (hq : 0 ≤ q) (hp : 0 < q) (f : X → X → D → D → ℝ) :
    W.U q * avg (m.game V q hq) (fun x y => ∑ u, ∑ v,
      charge (m.physical V) m.active q r p (m.tilt s q) x y u v*f x y u v) =
    r.gap*m.integrate q (fun z => W.mid q (s z.1) (s z.2)*∑ u, ∑ v, f z.1 z.2 u v) -
      p.h*(q*m.activeLoss (fun x y => ∑ u, ∑ v, if V x y u v then 0 else f x y u v)) := by
  rw [← avg_eq]
  unfold integrate activeLoss
  simp only [Finset.mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun z _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  dsimp only
  rw [← mul_assoc,m.price_at V s r p hp]
  split <;> ring

end

/-! Dinur/paper/costdirect.tex eq:directS and costrest.tex eq:inspect.
The remaining game argument can use just the concrete unnormalized
costs, a finite family of prices and the independent midpoint. -/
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

/-- Unnormalized direct estimate on the projected vectors. -/
def Estimate (m : Menu X) (V : X → X → D → D → Bool) (hq : 0 ≤ q)
    (price : J → Penalty) (r : Rates) (p : Price) : Prop :=
  ∀ (U K : Type) [Fintype U] [Fintype K] [DecidableEq U] [DecidableEq K]
    (S : Exposure (m.game V q hq) price U K), Separate S →
    r.gap*(N₂ (center S)+spread S) ≤
      p.h*(q*m.activeLoss (Signal.loss S)) + p.t*m.integrate q (fun z => S.D z.1 z.2)

variable {r : Rates} {p : Price}

/-- Convert the vector estimate into the signed one-coordinate cost inequality. -/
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

/-- The fresh game and the two changes of measure are constructed explicitly. -/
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

end MIPStar.GapFormal.ScalePrice.Menu

/-! Dinur/paper/costscaleprice.tex sec:scaleprice. Conditional bridge
from single-exposure estimates to the actual finite description. -/
namespace MIPStar.GapFormal.ScalePrice
open Signal Finset Connes.Dinur
set_option maxHeartbeats 1000000

variable {X D : Type} [Fintype X] [Fintype D] [Nonempty X] [Nonempty D]
  {J : Type} [Fintype J] {m : Menu X} {V : X → X → D → D → Bool}
open SecantRun Image

/-- sec:scaleprice. Turn the three simultaneous estimates into an uncapped trial with the
physical marginal. -/
theorem Menu.from_estimates_trial (v : m.Valid) (o : m.Rational) (c : Codec widths X D)
    (f : m.Profile c.kind) (cmp : Comparison (m.physical V)) (mirror : Mirrors V)
    (seen : Visible (m.physical V) c c) (price : Fin 3 → J → Penalty)
    (est : ∀ i, m.Estimate V (rowSigns i).1.le (price i) (rates i) (prices i)) :
    HasTrial := by
  let t := Menu.slot v o c f cmp mirror seen
  exact ⟨X,D,_,_,m.physical V,c,inferInstance,t,
    scaled_power t.nz t.comparison (fun i => Menu.inspected v f.typed i (est i))⟩

end MIPStar.GapFormal.ScalePrice
