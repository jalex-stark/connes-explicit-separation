import Connes.GapFormal.LargerResidual

/-! Dinur/paper/costdecode.tex eq:stop and costgrove.tex eq:larger.
The auxiliary residual pays for physical failure up to the SH term. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

variable [Nonempty F] {S : Scan F ι} {f : A → Point F → F}
local notation "Pts" => (Draw.uniform (Point F))
namespace Player
variable (m : Player S f)

/-- The cubic correction pays for the excess of physical failure over the residual (eq:stop). -/
theorem excess : m.failure-m.W ≤ (106/100:ℝ) • (m.good*m.H) := by
  have h : m.part (retention - id^2) ≤ m.part ((106/100:ℝ) • (id^2*(1-id))) :=
    m.part_le fun _ a b => retain_gap a b
  rw [part_sub,part_good,part_scale,part_H] at h
  rw [failure,W,sub_sub_sub_cancel_left]
  exact h

/-- Retain the lower bound supplied by the polynomial branch (eq:stop). -/
theorem retained : (51/100:ℝ) • ((1/2:ℝ) • m.P + m.good) ≤ m.N := by
  rw [← m.part_good,← m.part_one,← part_scale,← part_add,← part_scale]
  exact m.part_le fun z _ _ => by
    change 51/100*((1/2:ℝ)*1+z^2) ≤ retention z
    rw [mul_one]
    exact le_max_left _ _

/-- Restore a function equal to one at the fallback eigenvalue (eq:stop). -/
lemma separate (g : ℝ → ℝ) (k : g (1/2) = 1) :
    m.T₀ + m.part g = fc m.Z_pos g := by simpa only [k,one_smul] using m.decomp g

/-- Split the complement of the label part into fallback and remaining labels (eq:stop). -/
lemma unit_split (g : ℝ → ℝ) : 1 - m.part g = m.T₀ + m.part (1-g) := by
  rw [part_sub,part_one,P]
  abel

/-- Bound physical failure by twice the dual deficit (eq:stop). -/
theorem stop : m.failure ≤ (2:ℝ) • m.H := by
  have h : m.part (1-id^2) ≤ m.part ((2:ℝ) • (1-id)) := by
    apply m.part_le
    intro x _ _
    change 1-x^2 ≤ 2*(1-x)
    nlinarith [sq_nonneg (x-1)]
  rw [failure,← m.part_good,unit_split]
  refine (add_le_add_right h _).trans_eq ?_
  rw [m.separate _ (by norm_num),map_smul,map_sub,map_one,fc_id]
  rfl

/-- Reciprocal spectral function of the dual (eq:stop). -/
def invZ := fc m.Z_pos (fun x => 1/x)

/-- The residual is at most the inverse dual minus the identity (eq:stop). -/
lemma inverse_cap : m.W ≤ m.invZ - 1 := by
  let r := fun x : ℝ => 1/x
  have h : m.part (1-retention) ≤ m.part (r-1) :=
    m.part_le fun x _ _ => residual_cap (z:=x)
  rw [W,N,unit_split]
  refine (add_le_add_right h _).trans_eq ?_
  rw [m.separate _ (by norm_num [r]),map_sub,map_one]
  rfl

end Player
#print axioms Player.excess
#print axioms Player.retained
#print axioms Player.stop
#print axioms Player.inverse_cap
end Grove
end MIPStar.GapFormal.ScalePrice
