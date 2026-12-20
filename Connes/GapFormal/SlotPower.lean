import Connes.GapFormal.SlotPerfect
import Connes.GapFormal.CurveResult
import Connes.GapFormal.Schedules

/-! costfirst.tex. The intermediate game on 65,536 independent coordinates. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First.Slot
open Signal (Draw)
open Arc Stage Finset
open Wide (V Answer Lines through readAt Outcome)
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F A B Z : Type} [Field F] [Fintype F]
local notation "U" => Draw.uniform

variable [CharP F 2] [Algebra (ZMod 2) F] (r : Root F) (e : Frame F) (c : Check)
variable (d : Control F)

/-- The correlated game before the square (sec:intermediate). -/
def intermediate := (game r e c d).pow 65536

variable (q : Fintype.card F = 2^18)
include q

/-- Carry perfect commuting witness data to the 65536-coordinate intermediate game
(sec:intermediate). -/
theorem joint_mirrors : Mirrors (intermediate r e c d).V := by
  obtain ⟨Z,D,_,S,l,h,f,g,win⟩ := mirrors r e c d q
  refine ⟨_,_,_,S.pow 65536,fun x i => l (x i),fun y i => h (y i),
    fun x a i => f (x i) (a i),fun y b i => g (y i) (b i),?_⟩
  intro x y a b k
  simp only [intermediate,Game.pow,decide_eq_true_eq]
  exact fun i => win _ _ _ _ (S.proj k i)

/-- Last display of sec:intermediate with genuine finite and commuting values. -/
theorem repeated :
    (intermediate r e c d).coValue = 1 ∧
    (intermediate r e c d).qValue < 1-20986/100000 := by
  have v := certified_power (game r e c d)
    (A:=2048) (B:=217) (n:=65536) (g:=341546361752/100)
    (comparison r e c d) (finite r e c d q) (by norm_num)
    (co r e c d q) (correlation r e c d)
    (by norm_num [passRate]) (by norm_num [passRate])
    (by decide) (by norm_num [passRate]) (by decide)
    (fun _ _ b m _ a => RateCert.iterate b m a)
  exact ⟨v.1,v.2.trans_lt RateCert.cutoff⟩

#print axioms joint_mirrors
#print axioms repeated
end MIPStar.GapFormal.ScalePrice.First.Slot
