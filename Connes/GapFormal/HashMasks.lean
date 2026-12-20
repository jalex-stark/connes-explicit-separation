import Connes.GapFormal.HashCollision

/-! Dinur/paper/costreuse.tex eq:merged (costshort.tex). In the
comparison law two independent coefficient draws still share their
nine norm bits. The tag law is used unchanged for upper bounds. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Hash
open Signal Wire Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [CharP F 2]

variable [Fintype F] (q : Fintype.card F = 2^18)
variable (π : K F →+ Bits) (hπ : Function.Surjective π)

/-- All seven-bit field readouts (eq:merged). -/
abbrev FunctionSet (F : Type) := F → Seven

/-- Key-indexed readout laws with fixed-key single and averaged double collision probabilities
(eq:merged). -/
structure Masks (F : Type) [Fintype F] where
  atKey : Nine → Draw (FunctionSet F)
  fixed : ∀ a x y, y ≠ x → (atKey a).E (fun k => hit k x y) = chi
  joint : ∀ x y z, y ≠ x → z ≠ x → z ≠ y →
    (Draw.uniform Nine).E (fun a => (atKey a).E fun k => hit k x y*hit k x z) = chi*chi

namespace Masks
variable (m : Masks F)
/-- Unconditional readout with a uniform nine-bit key (eq:merged). -/
def random := (Draw.uniform Nine).bind m.atKey
/-- Two independent readouts conditional on the same nine-bit key (eq:merged). -/
def coupled := (Draw.uniform Nine).bind (fun a => (m.atKey a).product (m.atKey a))

omit [Field F] [CharP F 2] in
/-- A distinct pair collides with probability one in 128 under the unconditional draw
(eq:merged). -/
lemma mean {x y : F} (h : y ≠ x) : m.random.E (fun k => hit k x y) = chi := by
  simp only [random,Draw.bind_E,m.fixed _ x y h,Draw.const]

omit [Field F] [CharP F 2] in
/-- Two collisions with a common first input and three distinct inputs have probability χ²
(eq:merged). -/
lemma both {x y z : F} (h : y ≠ x) (k : z ≠ x) (e : z ≠ y) :
    m.random.E (fun w => hit w x y*hit w x z) = chi*chi := by
  rw [random,Draw.bind_E,m.joint _ _ _ h k e]

/-- Exact slot marginal and weighted domination for two distinct batch positions (eq:merged). -/
structure Fits (b : Codes.Bundle F) : Prop where
  single : ∀ f, b.law.E (fun t => (Draw.uniform Prism.Slot).E (fun i => f (b.hash t i))) =
    m.random.E f
  joint : ∀ f, (∀ i j, 0 ≤ f i j) →
    Prism.factor*m.coupled.E (fun z => f z.1 z.2) ≤
      b.law.E (fun t => Prism.pair (b.hash t) f)

end Masks

/-- Construct the conditional readout laws from trace, norm and binary projection (eq:merged). -/
def masks : Masks F where
  atKey a := (Draw.uniform F).map fun r => compress q π r (nine q a)
  fixed a x y h := by rw [Draw.map_E]; exact one q π hπ h _
  joint x y z h k e := by
    simp only [Draw.map_E]
    rw [Draw.flip]
    refine Eq.trans (Draw.cong _ fun r => uniform_equiv (nine q)
      (fun a => hit (compress q π r a) x y*hit (compress q π r a) x z)) ?_
    exact two q π hπ h k e

/-- Use the 29-bit design and shared nine-bit component to build the actual batch (eq:merged). -/
def bundle (d : Prism.Design F) (s : Fin 12 ↪ F) : Codes.Bundle F where
  slots := s
  law := d.p.product (Draw.uniform Nine)
  rational := d.rational.product (FiniteOdds.uniform Nine)
  hash t i := compress q π (d.R t.1 i) (nine q t.2)

#print axioms Masks.mean
#print axioms Masks.both
#print axioms masks
#print axioms bundle
end MIPStar.GapFormal.ScalePrice.Hash
