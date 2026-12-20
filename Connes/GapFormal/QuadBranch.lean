import Connes.GapFormal.QuadFree

/-! costpower.tex, eq:quadratic. One fresh comparison for a common summary. -/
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
variable [Fintype O] [DecidableEq X] [DecidableEq Y] [DecidableEq ι] [DecidableEq κ]
  {h : Letters p z} {k : Letters q w} {S : I → Op ι} {T : J → Op κ}
  {e : O → I → A → Op ι} {f : O → J → B → Op κ}
  (L : Letters.Lifted h S e) (R : Letters.Lifted k T f) (v : ι × κ → ℂ)
  {δ r : ℝ}


/-- Exact bad mass at one outside position, prior to summing over the summaries (eq:quadratic). -/
def bad (G : Game X Y A B) (p : Draw I) (q : Draw J) (z : O → I → X)
    (w : O → J → Y) (v : ι × κ → ℂ) (e : O → I → A → Op ι) (f : O → J → B → Op κ)
    (a : O) :=
  p.E fun i => q.E fun j => ∑ b, ∑ c, if G.V (z a i) (w a j) b c then 0 else
    pair v (e a i b) (f a j c)

/-- Mean Gram operator of a fresh branch's deviation from the common summary (eq:quadratic). -/
def diff (a : O) := mix (UX).w fun x => gram (L.V a x - L.W)

/-- The variance transfer from lem:correlated at zero correlation avoids
a triangle inequality between the two changes of local factor. -/
theorem branch (g : Free G) (ht : G.total ≠ 0) (hq : G.qValue ≤ 1-δ)
    (hd : 0 ≤ δ) (hr : 0 < r) (hu : r ≤ 1) (a : O) :
    r*(1-r)*δ * pair v (mix p.w S) (mix q.w T) -
      (1-r)*bad G p q z w v e f a ≤
    r*(pair v (diff L a) (mix q.w T) + pair v (mix p.w S) (diff R a)) := by
  let Z := fun x y => (L.V a x ⊗ₖ R.V a y) *ᵥ v
  let U := fun x => (L.V a x ⊗ₖ R.W) *ᵥ v
  let V := fun y => (L.W ⊗ₖ R.V a y) *ᵥ v
  have H := GapFormal.transfer ht hq hd
    (correlation_product G _ _ (UX).total (UY).total g) le_rfl zero_lt_one hr hu
    (L.P a) (R.P a) Z U V
  have b : avg G (fun x y => event (Z x y) (L.P a x) (R.P a y) (reject G x y)) =
      bad G p q z w v e f a := by
    have inv (b : Bool) (t : ℝ) : (if !b then t else 0) = (if b then 0 else t) := by
      cases b <;> rfl
    simp only [event,Z,reject,pair_factor,L.ref,R.ref,inv,bad_mix]
    exact restore h k g a (fun x y i j => ∑ b, ∑ c, if G.V x y b c then 0 else
      pair v (e a i b) (f a j c))
  rw [b,sub_zero,one_mul] at H
  simp only [Z,U,V,← Matrix.sub_mulVec,← tensor_sub_l,← tensor_sub_r,
    sq_factor,g.pairMean,L.mean,R.mean] at H
  exact H

#print axioms branch
end MIPStar.GapFormal.Power
