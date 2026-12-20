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

/-- A fixed question gives an affine fiber. A block restriction only needs the preceding outputs.
All fields use the full seed space with zero padding (sec:packed). -/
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

/-- Sample from the affine fiber using a base point and a kernel vector (sec:packed). -/
def draw (q : Q) (k : V) := L.base q + L.kern q k

/-- Rewrite a sample on the fiber of an existing seed as a translation (sec:packed). -/
lemma coupling (s k : V) : draw L (L.ask s) (s+k) = s + L.kern (L.ask s) k := by
  rw [draw,map_add,← add_assoc,L.section_eq]

/-- Split the adaptive kernel into contributions from three blocks (sec:packed). -/
lemma block_sum (q : Q) (s : V) :
    L.kern q s = L.cut 0 (L.head 0 q) s + L.cut 1 (L.head 1 q) s + L.cut 2 (L.head 2 q) s := by
  rw [← L.localize,← L.localize,← L.localize,← map_add,← map_add,L.split]

#print axioms coupling
#print axioms block_sum
end MIPStar.GapFormal.ScalePrice.Sampler
