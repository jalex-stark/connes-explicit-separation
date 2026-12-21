import Connes.GapFormal.MenuLower

/-! costfree.tex and costpacked.tex, sec:packed. A three-block adaptive linear sampler. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Sampler
open Connes.Dinur Connes.Dinur.BridgePath
open Incidence (Pairing Plane Design Label)
open Travel (Scheme)
open Passage (Fiber)
open Finset
open scoped Classical
set_option maxHeartbeats 750000
set_option synthInstance.maxSize 4096

section

/-- A fixed question gives an affine fiber. A block restriction only needs the preceding outputs.
All fields use the full seed space with zero padding. -/
structure Plan (F Q V : Type) [Field F] [AddCommGroup V] [Module F V] where
  ask : V → Q
  head : Fin 3 → Q → Q
  piece : Fin 3 → V →ₗ[F] V
  kern : Q → V →ₗ[F] V
  cut : Fin 3 → Q → V →ₗ[F] V
  base : Q → V
  split : ∀ s, piece 0 s + piece 1 s + piece 2 s = s
  project : ∀ q s, kern q (kern q s) = kern q s
  localize : ∀ q i s, kern q (piece i s) = cut i (head i q) s
  subset : ∀ i o s, piece i (cut i o s) = cut i o s
  stable : ∀ s k, ask (s + kern (ask s) k) = ask s
  section_eq : ∀ s, base (ask s) + kern (ask s) s = s
  earlier : ∀ s i k, head i (ask (s + piece i k)) = head i (ask s)

variable {F Q V : Type} [Field F] [AddCommGroup V] [Module F V]
    (L : Plan F Q V)

/-- Sample from the affine fiber using a base point and a kernel vector. -/
def draw (q : Q) (k : V) := L.base q + L.kern q k

/-- Rewrite a sample on the fiber of an existing seed as a translation. -/
lemma coupling (s k : V) : draw L (L.ask s) (s+k) = s + L.kern (L.ask s) k := by
  rw [draw,map_add,← add_assoc,L.section_eq]

/-- Split the adaptive kernel into contributions from three blocks. -/
lemma block_sum (q : Q) (s : V) :
    L.kern q s = L.cut 0 (L.head 0 q) s + L.cut 1 (L.head 1 q) s + L.cut 2 (L.head 2 q) s := by
  rw [← L.localize,← L.localize,← L.localize,← map_add,← map_add,L.split]

end

/-! costcircuit.tex. Comparing whole blocks including zero pivot positions (sec:packing). -/
variable {F Q V : Type} [Field F] [AddCommGroup V] [Module F V]
    (L : Plan F Q V)
variable [CharP F 2] (P : Pairing F V)

/-- Reference reading of a seed block. -/
def tag (i : Fin 3) (z : Q × V) := (L.head i z.1,P.pull (L.piece i) z.2)
/-- Joint reading using the adaptive restriction at a question. -/
def reply (i : Fin 3) (z : Q × V) := (z.1,P.pull (L.cut i z.1) z.2)

/-- Agreement on a full block implies agreement after restriction. -/
lemma restrict {u w : V} (i : Fin 3) (o : Q)
    (h : P.pull (L.piece i) u = P.pull (L.piece i) w) :
    P.pull (L.cut i o) u = P.pull (L.cut i o) w := by
  apply P.injective
  funext k
  have a := congrArg (fun z => P.twist.bit z (L.cut i o k)) h
  simp only [P.pulled,L.subset] at a
  simpa only [P.pulled] using a

/-- The three compatible restricted readings determine the full pullback. -/
lemma together (q : Q) (u w : V)
    (h : ∀ i, P.pull (L.cut i (L.head i q)) u = P.pull (L.piece i) w) :
    P.pull (L.kern q) u = w := by
  apply P.injective
  funext k
  have e (i : Fin 3) :
      P.twist.bit u (L.cut i (L.head i q) k) = P.twist.bit w (L.piece i k) := by
    rw [← P.pulled,h,P.pulled]
  rw [P.pulled,block_sum]
  rw [P.twist.right,P.twist.right,e,e,e]
  rw [← P.twist.right,← P.twist.right,L.split]

variable [DecidableEq V]

/-- All four non-square comparisons in an old orientation use the same padded words. -/
def scheme : Scheme Q V where
  mark q u k := P.twist.bit u (L.kern q k)
  linear q u := (P.twist.right u).comp (L.kern q).toAddMonoidHom
  test := tag L P
  ref := reply L P
  block i := P.pull (L.piece i)
  bad i u z := decide (P.pull (L.cut i z.1) u ≠ z.2)
  combine z u e := by
    simp only [tag,decide_eq_false_iff_not,not_not] at e
    funext k
    rw [← together L P z.1 u z.2 e,P.pulled,L.project]
  agree i z u h := by
    simp only [reply,decide_eq_false_iff_not,not_not]
    exact restrict L P i z.1 h

/-- Package the adaptive sampler as a fiber with the required phase comparisons. -/
def fiber : Fiber P.twist L.ask (scheme L P) where
  sample := draw L
  factor s k u := by rw [coupling,P.twist.right]; rfl

end MIPStar.GapFormal.ScalePrice.Sampler
