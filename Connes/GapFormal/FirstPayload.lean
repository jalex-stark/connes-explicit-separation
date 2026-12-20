import Connes.GapFormal.FirstExtension

/-! costfirst.tex. The comparison bits and type-specific legality checks. -/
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


/-- Two comparison coordinates and a separate legality coordinate for each player
(sec:intermediate). -/
abbrev Index := Fin 2 ⊕ Bool
/-- Random grid selector point and linear weights on the comparison rows (sec:intermediate). -/
abbrev Weight (F : Type) := Wide.V F × (Index → F)
variable (r : Root F) (e : Frame F)
local notation "Pts" => (Draw.uniform (Wide.V F))
variable (c : Check) (d : Bool) (p : Pair F)

/-- Comparison bits and the legality test assigned to this side (sec:intermediate). -/
def terms (z : Wide.V F) (y : F) : Index → F
  | .inl i => summary r e c d i p z y
  | .inr i => if i = d then phi y else 0

/-- Multiply a random linear combination of the terms by the grid selector (sec:intermediate). -/
def payload (w : Weight F) (z : Wide.V F) (y : F) :=
  mark w.1 z * ∑ i, w.2 i * terms r e c d p z y i

variable (z : F → Wide.V F) (h : ∀ i, Degree 1 (fun t => z t i))

include h in
/-- The comparison table has degree at most 56 along affine paths (sec:intermediate). -/
lemma tab_degree (i : Fin 2) (a : Fin 4) :
    Degree 56 (fun t => tab r e c d i p (z t) a) := by
  unfold tab
  refine Degree.sum (n:=56) (v:=fun u t => flags r e p.1 (z t) u *
    ∑ v, flags r e p.2 (z t) v * ↑₂ (c.bit d i u v a)) fun u => ?_
  refine (flags_degree r e z h _ _).mul (m:=28) ?_
  exact Degree.sum (v:=fun v t => flags r e p.2 (z t) v * ↑₂ (c.bit d i u v a))
    (fun v => (flags_degree r e z h _ v).mul (Degree.const 0 _))

variable {n : ℕ} {y : F → F} (g : Degree n y)

include g h in
/-- Allow for the cubic answer selector in the summary degree (sec:intermediate). -/
lemma summary_degree (i : Fin 2) :
    Degree (56+3*n) (fun t => summary r e c d i p (z t) (y t)) := by
  refine Degree.sum (v:=fun a t => tab r e c d i p (z t) a * (1+(y t+r.sym a)^3)) fun a => ?_
  exact (tab_degree r e c d p z h i a).mul ((Degree.const _ 1).add
    ((g.add (Degree.const n _)).pow 3))

include g h in
/-- Combine the summary and legality degree bounds (sec:intermediate). -/
theorem terms_degree (i : Index) :
    Degree (max (56+3*n) (4*n)) (fun t => terms r e c d p (z t) (y t) i) := by
  rcases i with i|i
  · exact (summary_degree r e c d p z h g i).mono (le_max_left _ _)
  by_cases k : i = d
  · simp only [terms,if_pos k,phi]
    exact ((g.pow 4).add (g.mono (by omega))).mono (le_max_right _ _)
  simp only [terms,if_neg k]
  exact Degree.const _ _

#print axioms terms_degree
end MIPStar.GapFormal.ScalePrice.First
