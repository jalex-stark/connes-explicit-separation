import Connes.GapFormal.Stage2Game

/-! costfree.tex. One block with a pivot section. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Feed
open Connes.Dinur Connes.Dinur.Bridge BridgeJoin
open Signal (Draw)
open First First.Arc First.Stage First.Slot
open Wide (V Answer Lines through)
open Incidence (Pairing Design)
open Sampler (Plan)
open Matrix Finset
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
local notation "U" => Draw.uniform


/-- For fixed preceding outputs every block is linear with a right inverse (sec:freegame). -/
structure Access (F A X : Type) [Field F] [AddCommGroup A] [Module F A]
    [AddCommGroup X] [Module F X] where
  get : A →ₗ[F] X
  put : X →ₗ[F] A
  back : ∀ x, get (put x) = x

variable {F : Type} [Field F]
    {A B C X Y Z : Type} [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
    [AddCommGroup C] [Module F C] [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [AddCommGroup Z] [Module F Z]

namespace Access

variable (a : Access F A X)

/-- Project onto the kernel of the readout using its chosen section (sec:freegame). -/
def ker : A →ₗ[F] A := LinearMap.id - a.put.comp a.get

/-- Evaluate the complementary projection by subtracting the restored readout (sec:freegame). -/
lemma ker_app (s : A) : a.ker s = s - a.put (a.get s) := rfl

/-- The restored readout and the kernel projection sum to the seed (sec:freegame). -/
lemma restore (s : A) : a.put (a.get s) + a.ker s = s := by
  rw [ker_app,add_sub_cancel]

/-- The kernel projection has zero readout (sec:freegame). -/
lemma vanishes (s : A) : a.get (a.ker s) = 0 := by
  rw [ker_app,map_sub,back,sub_self]

/-- Moving along the kernel preserves the readout (sec:freegame). -/
lemma stable (s k : A) : a.get (s + a.ker k) = a.get s := by
  rw [map_add,vanishes,add_zero]

/-- The complementary projection is idempotent (sec:freegame). -/
lemma proj (s : A) : a.ker (a.ker s) = a.ker s := by
  rw [ker_app,vanishes,map_zero,sub_zero]

/-- Read through a section of a larger block (sec:freegame). -/
def down (b : Access F X Y) : Access F A Y where
  get := b.get.comp a.get
  put := a.put.comp b.put
  back y := by simp only [LinearMap.comp_apply,back]

/-- Combine two readouts and sections on a product (sec:freegame). -/
def pair (b : Access F B Y) : Access F (A × B) (X × Y) where
  get := a.get.prodMap b.get
  put := a.put.prodMap b.put
  back y := by simp only [LinearMap.prodMap_apply,back]

end Access
#print axioms Access.stable
#print axioms Access.proj
#print axioms Access.pair
end MIPStar.GapFormal.ScalePrice.Feed
