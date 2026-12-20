import Connes.GapFormal.WidePairs

/-! costlines.tex. Scalar second moment including repeated parameters. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Wide
open Signal (Draw)
open Wire Grove.Decode Finset SumTest
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F A I : Type} [Field F] [Fintype F]
local notation "Par" => (Draw.uniform F)
local notation "δ₀" => Grove.Decode.miss

local notation "Pts" => (Draw.uniform (V F))
local notation "Lns" => (Draw.uniform (V F × V F))
local notation "Dirs" => (Draw.uniform (V F × F))

variable (q : Fintype.card F = 2^18)
include q in
/-- A repeated parameter has mass one over the field size (sec:planes). -/
lemma diagonal (i : F) (x : ℝ) :
    (Par).E (fun j => if i = j then x else 0) = 1/262144*x := by
  simp only [Draw.uniform,Draw.E,← Finset.mul_sum,sum_ite_eq,mem_univ,if_true]
  rw [q]
  norm_num

variable (f : V F → ℝ)

/-- Compute the centered product at two parameters on the same line (sec:planes). -/
lemma products (i j : F) :
    (Lns).E (fun w => f (run w i) * f (run w j)) =
    ((Pts).E f)^2 + if i = j then Moving.variance (Pts) f else 0 := by
  by_cases a : i = j
  · rw [if_pos a,a]
    simp only [← sq,single j (fun x => (f x)^2),Moving.variance]
    ring
  rw [if_neg a,add_zero,pair a (fun x y => f x * f y)]
  simp only [Draw.scale,Draw.scale',sq]

include q in
/-- The variance of a random line mean is divided by the field size (sec:planes). -/
lemma along_second :
    (Lns).E (fun w => ((Par).E fun i => f (run w i))^2) =
    ((Pts).E f)^2 + 1/262144 * Moving.variance (Pts) f := by
  have h (w : V F × V F) : ((Par).E fun i => f (run w i))^2 =
      (Par).E (fun i => (Par).E fun j => f (run w i) * f (run w j)) := by
    simp only [Draw.scale,Draw.scale',sq]
  simp_rw [h]
  rw [Draw.flip]
  refine Eq.trans (Draw.cong _ (g := fun _ => ((Pts).E f)^2 +
    1/262144 * Moving.variance (Pts) f) ?_) (Draw.const ..)
  intro i
  rw [Draw.flip]
  simp only [products,Draw.add,Draw.const,diagonal q]

include q in
/-- Transfer the line variance bound to the uniform direction average (sec:planes). -/
lemma full : (Pts).E (lineVar f) = 1/262144 * Moving.variance (Pts) f := by
  have k := along_second q f
  rw [uniform_prod,Draw.flip] at k
  change (Pts).E (fun s => (Pts).E fun x => (along f s x)^2) = _ at k
  unfold lineVar
  simp only [sub_sq,Draw.add,Draw.sub,Draw.scale',Draw.scale,along_E,Draw.const,k]
  ring

#print axioms full
end MIPStar.GapFormal.ScalePrice.Wide
