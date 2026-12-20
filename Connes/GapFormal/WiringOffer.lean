import Connes.GapFormal.WiringCandidates

/-! costcircuit.tex. The exact old comparison attached to the seed. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Wiring
open Finset Circuit First Feed
open First.Slot (Control Mode Side Prompt Geo Private Shared Pad)
open Wide (V Answer)
open First.Stage (Triple Packet Step Node)
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F X I : Type} [Field F] {a b : Bank F X}

variable [Fintype F] [CharP F 2] (r : Root F)
variable [Algebra (ZMod 2) F] (e : Frame F) (c : Check) (i : Side)
    {v : X → Vault F} {y : X → Answer F}

/-- Compute the offer attached to the seed in the vault (sec:packing). -/
lemma offer (t : (vault e).Has a v) (g : View a y)
    (h : Active a (switches e) (fun x => seed (v x))) :
    Can a (153+9809*4+21*4)
      (fun b => View b (fun x => actual r e c (switches e) i (seed (v x)) (y x))) := by
  have w := seed_view ((vault_full e).get t)
  have p := (private_view i w).snd.snd.fst.seen
  have h₁ : (shared e).Has a (fun x => (seed (v x)).1.2) := t.snd.snd.fst
  have k := compute r e c (h.1 i) (h.1 (!i)) h₁ p g
  exact k.seq fun _ l j => output r e c (switches e) i (h.mono _ l) j

/-- Recover the seed from the vault component of the input (sec:packing). -/
def unpack (x : Vault F × Answer F) := seed x.1

/-- The circuit exposes the actual offer on the vault and answer (sec:packing). -/
def Observations (a : Bank F (Vault F × Answer F)) :=
  View a (fun x => Slot.ask (switches e) i (unpack x)) ∧
    View a (fun x => actual r e c (switches e) i (unpack x) x.2)

/-- Build all observations from the fields of the data input (sec:packing). -/
lemma build (q : Fintype.card F = 2^18) :
    Can (data e).bank ((4711+488*4) + (1029*4 + (153+9809*4+21*4)))
      (fun b => Observations r e c i b) := by
  have h := (data e).has.fst
  refine (active r e q h).seq ?_
  intro b l k
  have t := seed_view ((vault_full e).get (h.mono l))
  exact (sampler r (switches e) i t k).pair
    (offer r e c i (h.mono l) ((Input.full_free (Fin 460)).get ((data e).has.snd.mono l)) k)

#print axioms offer
#print axioms build
end MIPStar.GapFormal.ScalePrice.Wiring
