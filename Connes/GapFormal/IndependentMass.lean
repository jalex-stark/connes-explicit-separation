import Connes.GapFormal.MenuTable
import Connes.GapFormal.Center
import Connes.GapFormal.VectorCost

/-! Dinur/paper/costrest.tex and costreuse.tex. The observable density
at one uninspected coordinate gives the exact mean square at the independent
center. No role is adjoined to the argument of a player's measurement. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Menu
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

/-- The independent midpoint is unconditional, across addresses and formats (sec:inspect). -/
def center := m.ν.center m.ν S.u S.v
/-- Mean squared variation of the two vector families around their common center (sec:inspect). -/
def spread := m.ν.variation m.ν S.u S.v (center S)

omit [Nonempty X] [Fintype D] in
/-- Recover the raw integral by restoring the game total (sec:inspect). -/
lemma avg_eq (f : X → X → ℝ) :
    m.integrate q (fun z => f z.1 z.2) =
      W.U q * avg (m.game V q hq) f := by
  rw [avg_game,mul_div_cancel₀ _ (W.U_pos hq).ne']

/-- The left density recovers the independent left second moment (sec:inspect). -/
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

/-- The right density recovers the independent right second moment (sec:inspect). -/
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

/-- Express the weighted joint mass as center energy plus variation (sec:inspect). -/
theorem independent_mass (h : m.Typed s) (v : m.Valid) (hp : 0 < q) :
    m.integrate q (fun z => W.mid q (s z.1) (s z.2)*N₂ (S.z z.1 z.2)) =
      N₂ (center S) + spread S := by
  have hl := mass_left S h v hp
  have hr := mass_right S h v hp
  rw [spread,center,Draw.center_eq]
  unfold integrate at *
  simp only [W.mid,div_mul_eq_mul_div,← mul_div_assoc,add_mul,mul_add,← sum_div,
    sum_add_distrib,hl,hr]

/-- Bound common variation by 0.628 times the independently sampled charge (sec:inspect). -/
theorem separation (hc : separationPrice ∈ Set.range price) :
    spread S ≤ 628/1000 * m.independent.E (fun z => S.D z.1 z.2) := by
  have e := (m.ν.independent m.ν S.u S.v).trans
    (m.ν.mono fun x => m.ν.mono fun y => S.separation hc x y)
  simp only [Draw.scale] at e
  rw [independent,Draw.product_E,spread,center]
  linarith only [e]

#print axioms independent_mass
#print axioms separation
end MIPStar.GapFormal.ScalePrice.Menu
