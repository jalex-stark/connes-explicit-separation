import Connes.GapFormal.FirstDetect

/-! costfirst.tex. Uniform discrepancy bound on the initial sums. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First
open Signal (Draw)
open Wire Finset SumTest Power
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
local notation "Par" => (Draw.uniform F)
local notation "↑₂" => (algebraMap (ZMod 2) F)

variable (r : Root F) (e : Frame F)
local notation "Pts" => (Draw.uniform (Wide.V F))
variable (c : Check) (d : Bool) (p : Pair F)

/-- Sum the weighted payload over the entire grid (sec:intermediate). -/
def total (l : Wide.Outcome F) (w : Weight F) :=
  ∑ x, polyH r e c d p w l (grid r x)

/-- A selector point on the grid reads exactly one weighted row (sec:intermediate). -/
lemma at_grid (l : Wide.Outcome F) (a : Index → F) (x : Cells) :
    total r e c d p l (grid r x,a) = Power.linear a (row r e c d p l x) := by
  simp [total,polyH,payload,select,row,Power.linear]

/-- The grid sum has degree at most 459 in the affine selector path (sec:intermediate). -/
lemma total_degree (l : Wide.Outcome F) (a : Index → F) (u v : Wide.V F) :
    Degree 459 (fun t => total r e c d p l (Wide.shift u v t,a)) := by
  have h (j) : Degree 1 (fun t : F => Wide.shift u v t j) := by
    simp only [Wide.shift,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact (Degree.const 1 _).add (Wide.linear _)
  refine Degree.sum (v:=fun x t => polyH r e c d p (Wide.shift u v t,a) l (grid r x))
    fun x => ?_
  simp only [polyH,payload,symm (Wide.shift u v _)]
  exact (mark_path _ _ h).mul (Degree.const 0 _)

variable (q : Fintype.card F = 2^18) [DecidableEq F]
include q

/-- A losing pair of records gives equal grid sums only with small probability
(sec:intermediate). -/
theorem separate {a b : Wide.Outcome F}
    (h : (original e).V p.1 p.2 (recover r e a) (recover r e b) ≠ true) :
    (Draw.uniform (Weight F)).E (fun w =>
      if total r e c false p a w = total r e c true p b w then 1 else 0) ≤ 460/262144 := by
  obtain ⟨x,k⟩ := witness r e c p q h
  rw [uniform_prod,Draw.flip]
  let G (j : Index → F) (u : Wide.V F) :=
    total r e c false p a (u,j) - total r e c true p b (u,j)
  have m (j : Index → F) (v : Wide.V F) :
      Degree 459 (fun t => G j (Wide.shift (grid r x) v t)) := by
    simp only [G,show ∀ x y : F, x-y=x+(-1)*y by intro x y; ring]
    exact (total_degree r e c false p _ _ _ _).add (scale _ (total_degree r e c true p _ _ _ _))
  have l := double_test q G (grid r x) m (by
    simp only [G,sub_eq_zero,at_grid]
    refine Eq.trans ?_ (linear_collision q k)
    refine Draw.cong _ fun j => ?_
    split <;> simp_all only)
  simpa only [G,sub_eq_zero] using l

/-- Winning honest records give equal sums for every choice of weights (sec:intermediate). -/
theorem same {a b : Record F} (h : (original e).V p.1 p.2 a b = true) (w : Weight F) :
    total r e c false p (some (encode r e a)) w = total r e c true p (some (encode r e b)) w := by
  refine sum_congr rfl fun x _ => ?_
  change mark w.1 (grid r x) * Power.linear w.2 (row r e c false p (some (encode r e a)) x) =
    mark w.1 (grid r x) * Power.linear w.2 (row r e c true p (some (encode r e b)) x)
  rw [perfect_row r e c p q h x]

#print axioms separate
#print axioms same
end MIPStar.GapFormal.ScalePrice.First
