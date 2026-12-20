import Connes.GapFormal.RollHit

/-! costtranscript.tex. One fixed-vector inspection over all unexposed data. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First.Stage
open Signal (Draw)
open Wire Finset SumTest
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F G L : Type} [Field F] [Fintype F]
local notation "Pts" => (Draw.uniform (Wide.V F))
local notation "Par" => (Draw.uniform F)
local notation "Keys" => (Draw.uniform (Report F))

open HS Matrix Connes.Dinur Connes.Dinur.Bridge
open Connes.Dinur.BridgePath Real
variable {ι κ A B P : Type} [Fintype ι] [Fintype κ] [Fintype A] [Fintype B] [Fintype P]

namespace Rules
/-- Root cost multiplier for transferring to the prefix and back (sec:sums). -/
def fee := 1+√slope
/-- The combined multiplier is nonnegative (sec:sums). -/
lemma fee_nn : 0 ≤ fee := by unfold fee; positivity

/-- Combine forward transfer, secret comparison and weighted return in expectation (sec:sums). -/
theorem transfer (μ : Draw A) {x y a b e : A → ℝ}
    (hx : ∀ t, 0 ≤ x t) (hy : ∀ t, 0 ≤ y t) (ha : ∀ t, 0 ≤ a t)
    (h : ∀ t, √(e t) ≤ √(a t)+√(x t))
    (k : μ.E a ≤ μ.E b)
    (l : ∀ t, √(b t) ≤ √(y t)+√(slope*x t)) :
    √(μ.E e) ≤ √(μ.E y)+fee*√(μ.E x) := by
  have hs : 0 ≤ slope := by norm_num [slope]
  have w := μ.lift_add l hy (fun t => mul_nonneg hs (hx t))
  rw [μ.scale,sqrt_mul hs] at w
  have t := (μ.lift_add h ha hx).trans (add_le_add_left ((sqrt_le_sqrt k).trans w) _)
  rw [fee,add_mul,one_mul]
  linarith only [t]

end Rules

local notation "Pk" => (Draw.uniform (Packet F))

/-- Refreshing the present challenge preserves the packet distribution (sec:sums). -/
lemma renew (j : Step) (v : Packet F → ℝ) :
    (Pk).E v =
      (Pts).E (fun z => (Par).E fun t => (Keys).E fun k => v (Function.update z j t,k)) := by
  rw [uniform_prod,refresh j (fun z => (Keys).E fun k => v (z,k))]

#print axioms Rules.transfer
#print axioms renew
end MIPStar.GapFormal.ScalePrice.First.Stage
