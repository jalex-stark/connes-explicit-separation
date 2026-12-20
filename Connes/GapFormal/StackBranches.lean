import Connes.GapFormal.HalfMismatch

/-! Dinur/paper/costdecode.tex eq:cutoff. Each scalar branch of
D−Y' uses the same grouped stack, the same point and the actual PVM. -/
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

open Decoder
variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)


open Curve Real
variable [Field F] [DecidableEq F] {c : Chart F} {e : Geometry F} {f : A → Point F → F}
  (d : Design c e f) (M : Instruments F ι) (N : Instruments F κ)
  (m : Player (scan e M) f) (n : Player (scan e N) f)
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)

local notation "S₁" => (scan e M)
local notation "S₂" => (scan e N)
local notation "U₀" => (fun a => weight v (m.U a))
local notation "E₁" => (fun a => weight v (m.E a))

variable (Z : Op ι → Op κ → ι × κ → ℂ)

/-- Apply a single exclusive comparison branch with a local label weight (eq:cutoff). -/
def branch (c : Chart F) (a : A) (w : Line F) (t : F) :=
  let x := point c w t
  weight (Z (((S₁).M x).E (f a x)) (((S₂).P x w).E (f a x))) (m.U a)

include d in
/-- Transfer an outcome sum bound to the stack indexed by labels (eq:cutoff). -/
lemma budget_branch (r : ℝ)
    (b : ∀ (D : POVM F ι) (Q : Projectors F κ), weightAll D Q Z ≤ r * total v D Q) :
    ∑ a, Cloud.size₂ (branch M N m Z c a) ≤ r * e.rawP M N v := by
  rw [← half_total,d.lines,through_E,← Draw.scale]
  simp only [Cloud.size₂,← Draw.sum,← Draw.scale]
  refine Draw.mono _ fun w => Draw.mono _ fun t => ?_
  let x := point c w t
  let D := (S₁).M x
  let Q := (S₂).P x w
  exact (drop m (fun i => Z (D.E i) (Q.E i)) (fun a => f a x)).trans (b D Q)

include d in
/-- Ordinary disagreement pays for the left branch (eq:cutoff). -/
lemma branch_L :
    ∑ a, Cloud.size₂ (branch M N m (onlyL v) c a) ≤ e.rawP M N v :=
  (budget_branch v d M N m (onlyL v) 1 (fun D Q => by rw [one_mul]; exact first v D Q)).trans_eq
    (one_mul _)

include d in
/-- Ordinary disagreement pays for the right branch (eq:cutoff). -/
lemma branch_R :
    ∑ a, Cloud.size₂ (branch M N m (onlyR v) c a) ≤ e.rawP M N v :=
  (budget_branch v d M N m (onlyR v) 1 (fun D Q => by rw [one_mul]; exact second v D Q)).trans_eq
    (one_mul _)

/-- The right branch is supported on the matching outcome (eq:cutoff). -/
lemma branch_fixed (a : A) (w : Line F) (t : F) :
    ((d.screen ι N a).gate w).test t *ᵥ branch M N m (onlyR v) c a w t =
      branch M N m (onlyR v) c a w t := by
  rw [Design.single]
  unfold branch
  dsimp only
  rw [swap_weight,stays _ _ _ (HS.orth _ _)]

/-- The two branches sum to the local array minus the remote response (eq:cutoff). -/
lemma branch_sum (a : A) (w : Line F) (t : F) :
    localArray v M m a (point c w t) = branch M N m (onlyL v) c a w t +
      branch M N m (onlyR v) c a w t + (d.screen ι N a).response (weight v (m.U a)) w t := by
  simp only [branch,Cloud.response,Gate.sampled,Design.single,swap_weight]
  simp only [weight,
    ← mulVec_add,product_split,sub_add_cancel]
  rfl

end Grove
#print axioms Grove.budget_branch
#print axioms Grove.branch_fixed
#print axioms Grove.branch_sum
end MIPStar.GapFormal.ScalePrice
