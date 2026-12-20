import Connes.GapFormal.QuadRefill

/-! costpower.tex eq:quadratic. Independent quadratic power on explicit short addresses. -/
noncomputable section
namespace MIPStar.GapFormal.Power
open Signal ScalePrice.Channel Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096


open ScalePrice ScalePrice.Wire
variable {M F : Type} [Fintype M] [Field F]

variable {C X : Type} [AddCommGroup C] [Fintype C] [Fintype X] [Nonempty X]
  (d : Projection F C X)
variable [Fintype F] [DecidableEq F] [DecidableEq M]
variable {A B E Y : Type} [AddCommGroup E] [Fintype E]
  [Fintype Y] [Nonempty Y] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
  (e : Projection F E Y)
  {δ r v : ℝ} {G : Game X Y A B}


/-- Actual uniform game on the two coefficient arrays (eq:quadratic). -/
def powered (M : Type) [Fintype M] [DecidableEq M] (G : Game X Y A B) :=
  game G (word (M:=M) d) (word (M:=M) e)

/-- Power theorem with a rational free parameter r, avoiding roundoff in the optimized square
roots (eq:quadratic). -/
theorem quadratic (g : Free G) (cmp : Comparison G)
    (ht : G.total ≠ 0) (hq : G.qValue ≤ 1-δ)
    (hd : 0 ≤ δ) (hr : 0 < r) (hu : r ≤ 1) (hv : 0 ≤ v)
    (cert : ((1-r)*Fintype.card F + 2*r)*(1-v) ≤
      ((Fintype.card F : ℝ)^Fintype.card M * (Fintype.card F-1:ℝ)) * (r*(1-r)*δ) * v) :
    (powered d e M G).qValue ≤ v := by
  refine bound (G:=G) (x:=word (M:=M) d) (y:=word (M:=M) e) (inspect M F)
    (refill d) (refill e) g cmp ht hq hd hr hu (by positivity) hv ?_
  rw [outside_count,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub Fintype.card_pos,Nat.cast_one]
  exact cert

#print axioms powered
#print axioms quadratic
end MIPStar.GapFormal.Power
