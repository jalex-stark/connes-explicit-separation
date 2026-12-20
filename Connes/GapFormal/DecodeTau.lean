import Connes.GapFormal.DecodeCompare

/-! costrank.tex and eq:momentgoal in costdirections.tex. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 620000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]

namespace Decode
open Curve Bill

variable [Field F]
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)

variable (ρ : Reports F)
variable (g : Codes.Label F)


variable [CharP F 2] (q : Fintype.card F = 2^18)
include q

/-- A nearby legal label has mean report failure strictly below one half (eq:momentgoal). -/
lemma tau_lt (h : tariff ρ ≤ θ) (k : apart (Pts) (mode ρ) g.val ≤ 1/2) :
    tau ρ g < 1/2 := by
  by_contra! e
  have p : 0 ≤ 2*tau ρ g-1 := by linarith only [e]
  have i := compared ρ g q
  have j := (loss_le ρ).trans h
  unfold θ at j
  unfold radius Grove.h at i
  linarith only [i,j,mul_le_mul_of_nonneg_left k p]

/-- Control the mean square of point failure by the first two line moments (eq:momentgoal). -/
lemma zeta_square : (Pts).E (fun x => (zeta ρ g x)^2) ≤ (tau ρ g)^2 + W.s₀*tau ρ g := by
  have e := fail_var ρ g q
  unfold Moving.variance at e
  rw [across_mean] at e
  have k := (Pts).mono fun x => pow_le_pow_left₀ (zeta_nn ρ g x) (zeta_le ρ g x) 2
  exact k.trans (by rw [add_comm]; exact sub_le_iff_le_add.mp e)

/-- Relate the quadratic in mean line failure to point collision loss (eq:momentgoal). -/
lemma quadratic : 2*tau ρ g*(Score.edge-tau ρ g) ≤ loss ρ := by
  have i (x : Point F) : 2*zeta ρ g x - 2*(zeta ρ g x)^2 ≤
      1-mass (pointLaw ρ x).w := by
    unfold zeta
    linarith only [two_classes (pointLaw ρ x) (g.val x)]
  have k := (Pts).mono i
  rw [Draw.sub,Draw.scale,Draw.scale,Draw.sub,Draw.const] at k
  unfold Score.edge loss
  linarith only [zeta_lower ρ g q,zeta_square ρ g q,k]

/-- A label sufficiently close to the modes gives classical recovery (eq:momentgoal). -/
theorem recover_near (h : tariff ρ ≤ θ) (k : apart (Pts) (mode ρ) g.val ≤ 1/2) :
    Recovered ρ :=
  ⟨g,tau ρ g,tau_nn ρ g,tau_lt ρ g q h k,hit_tau ρ g,quadratic ρ g q⟩

#print axioms quadratic
#print axioms recover_near
end Decode
end Grove
end MIPStar.GapFormal.ScalePrice
