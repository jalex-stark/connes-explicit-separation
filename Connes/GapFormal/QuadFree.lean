import Connes.GapFormal.QuadLift

/-! costpower.tex eq:quadratic. Undo the posterior sampling on both sides. -/
noncomputable section
namespace MIPStar.GapFormal.Power
open Signal ScalePrice.Channel Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {O I J X Y A B ι κ : Type}
  [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
  [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]
  {p : Draw I} {q : Draw J} {z : O → I → X} {w : O → J → Y}
  {G : Game X Y A B}
local notation "UX" => Draw.uniform X
local notation "UY" => Draw.uniform Y


/-- The input letter pair is uniform and independent (eq:quadratic). -/
def Free (G : Game X Y A B) : Prop := ∀ x y, G.μ x y = (UX).w x * (UY).w y

omit [Fintype A] [Fintype B] in
/-- Expand free-game expectation as two independent uniform averages (eq:quadratic). -/
lemma Free.avg (g : Free G) (f : X → Y → ℝ) :
    GapFormal.avg G f = (UX).E fun x => (UY).E (f x) := by
  simp only [GapFormal.avg,g _ _,Draw.E,Finset.mul_sum,mul_assoc]

omit [Fintype A] [Fintype B] in
/-- Pairing the two uniform means gives the mean pairing (eq:quadratic). -/
lemma Free.pairMean (g : Free G) (v : ι × κ → ℂ) (S : X → Op ι) (T : Y → Op κ) :
    GapFormal.avg G (fun x y => pair v (S x) (T y)) = pair v (mix (UX).w S) (mix (UY).w T) := by
  rw [g.avg,pair_mix_l]
  simp only [pair_mix_r,Draw.E]

variable [DecidableEq X] [DecidableEq Y] (h : Letters p z) (k : Letters q w)
  (v : ι × κ → ℂ)

include h k in
omit [Fintype A] [Fintype B] in
/-- Undo the posterior sampling of a fresh coordinate on both sides (eq:quadratic). -/
lemma restore (g : Free G) (a : O) (f : X → Y → I → J → ℝ) :
    avg G (fun x y => (h.given a x).E fun i => (k.given a y).E (f x y i)) =
      p.E fun i => q.E fun j => f (z a i) (w a j) i j := by
  rw [g.avg]
  simp_rw [(UY).flip (h.given a _) (fun y i => (k.given a y).E (f _ y i))]
  refine (h.recover a (fun x i => (UY).E fun y => (k.given a y).E (f x y i))).trans ?_
  exact p.cong fun i => k.recover a (fun y j => f (z a i) y i j)

/-- Average the failure event over the two measurement families (eq:quadratic). -/
lemma bad_mix (p : Draw I) (q : Draw J) (E : I → A → Op ι) (F : J → B → Op κ)
    (V : A → B → Bool) :
    (∑ a, ∑ b, if V a b then 0 else
      pair v (mix p.w (fun i => E i a)) (mix q.w (fun j => F j b))) =
      p.E fun i => q.E fun j => ∑ a, ∑ b, if V a b then 0 else pair v (E i a) (F j b) := by
  simp only [Draw.sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  split
  · rw [q.const,p.const]
  · rw [pair_mix_l]
    simp only [Draw.E,pair_mix_r]

#print axioms Free.pairMean
#print axioms restore
#print axioms bad_mix
end MIPStar.GapFormal.Power
