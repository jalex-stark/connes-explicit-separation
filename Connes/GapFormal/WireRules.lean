import Connes.GapFormal.PromptSpace

/-! Dinur/paper/costprices.tex and costreuse.tex. Keep all compatible
equalities at a visible pair, including all intersection points of two
identical lines and all compatible hidden batch slots. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Wire
open Signal Moving Connes.Dinur SecantRun Finset
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096
open scoped Classical

variable {X Y F : Type} [Fintype X] [Fintype Y] [Fintype F]
variable [Nonempty F]

/-- The incidence and deterministic local functions specifying the trial. The direction index and
the point suffice to reconstruct a line (sec:prices). -/
structure Protocol (X Y F : Type) [Fintype F] where
  lines : Point F → Draw (Line F)
  batches : Draw (Batch F)
  atSlot : Batch F → Fin 12 → Point F
  scalar : Point F → Word F → F
  compress : Batch F → Fin 12 → F → Seven
  last : Pair X Y → Point F → F → F
  total : Report F → F
  eval : F → Report F → F
  hash : Index → Report F → Nine

namespace Protocol
variable (e : Protocol X Y F)

/-- Compute the final point claim from the sampled line readout (sec:prices). -/
def point (i : Pair X Y) (r : Packet F) (b : Reply F) :=
  e.last i r.1 (e.scalar r.1 b.1)

/-- Read two adjacent claims and the corresponding tag from the full reply (sec:prices). -/
def triple (j : Fin 18) (b : Reply F) :=
  ((b.2.2.1.1 j.castSucc,b.2.2.1.1 j.succ),b.2.2.1.2 j)

/-- Compute incoming sum, outgoing evaluation and hash from the short reply (sec:prices). -/
def fields (r : Packet F) (j : Fin 18) (b : Reply F) :=
  ((e.total b.2.2.2,e.eval (r.1 j) b.2.2.2),e.hash r.2 b.2.2.2)

/-- Each compared summary can be observed by all its Boolean coordinates. This also handles a
different number of comparisons at each pair (sec:prices). -/
inductive Edge : Prompt X Y F → Prompt X Y F →
    (Reply F → Bool) → (Reply F → Bool) → Prop
  | P (i : Site X Y) (z : Point F) (v w : Line F)
      (hv : (e.lines z).w v ≠ 0) (hw : (e.lines z).w w ≠ 0) (k : F → Bool) :
      Edge (line i v) (line i w)
        (fun b => k (e.scalar z b.1)) (fun b => k (e.scalar z b.1))
  | J (i : Site X Y) (u : Batch F) (s : Fin 12) (w : Line F)
      (hw : (e.lines (e.atSlot u s)).w w ≠ 0) (k : Seven → Bool) :
      Edge (line i w) (batch i u)
        (fun b => k (e.compress u s (e.scalar (e.atSlot u s) b.1))) (fun b => k (b.2.1 s))
  | A (i : Pair X Y) (r : Packet F) (w : Line F)
      (hw : (e.lines r.1).w w ≠ 0) (k : F → Bool) :
      Edge (line (front i) w) (full i r)
        (fun b => k (e.point i r b)) (fun b => k (b.2.2.1.1 (Fin.last 18)))
  | C (i : Pair X Y) (r : Packet F) (j : Fin 18) (k : (F × F) × Nine → Bool) :
      Edge (full i r) (short i j (past j r.1))
        (fun b => k (triple j b)) (fun b => k (e.fields r j b))
  | B (i : Pair X Y) (r u : Packet F) (k : F → Bool) :
      Edge (full (back i) u) (full i r)
        (fun b => k (b.2.2.1.1 0)) (fun b => k (b.2.2.1.1 0))

/-- All comparisons compatible with this ordered visible pair must pass (sec:prices). -/
def check (x y : Prompt X Y F) (b d : Reply F) : Prop :=
  ∀ f g, e.Edge x y f g → f b = g d

/-- Check both orders of all compatible comparisons (sec:prices). -/
def verify (x y : Prompt X Y F) (b d : Reply F) : Bool :=
  decide (e.check x y b d ∧ e.check y x d b)

omit [Fintype X] [Fintype Y] [Nonempty F] in
/-- Acceptance forces equality for each compatible edge (sec:prices). -/
lemma test {U : Type} {x y : Prompt X Y F} {b d : Reply F}
    {f g : Reply F → U} (h : e.verify x y b d)
    (a : ∀ k : U → Bool, e.Edge x y (fun b => k (f b)) (fun b => k (g b))) :
    f b = g d := by
  have he := (of_decide_eq_true h).1 _ _ (a (fun u => decide (f b = u)))
  simpa only [decide_true,eq_comm (a:=true),decide_eq_true_eq] using he

omit [Fintype X] [Fintype Y] [Nonempty F] in
/-- The visible predicate is symmetric under exchange of players (sec:prices). -/
lemma swap {x y : Prompt X Y F} {b d : Reply F} (h : e.verify x y b d) :
    e.verify y x d b := decide_eq_true (of_decide_eq_true h).symm

end Protocol
#print axioms Protocol.test
#print axioms Protocol.swap
end MIPStar.GapFormal.ScalePrice.Wire
