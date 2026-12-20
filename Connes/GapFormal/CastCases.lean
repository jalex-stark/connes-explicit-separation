import Connes.GapFormal.CastPrior

/-! sec:packed. Perfect support for every prompt pair. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.StagePlay
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open Incidence (Pairing Plane Design Label)
open Square (Action same_sign)
open Matrix Finset
open scoped MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
open Bell Sampler Tableau
open BridgeHybrid (group mismatch)

variable {F V Q I C : Type} [Field F] [Fintype F] [CharP F 2]
    [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V]
    [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    (G : Design F V) (p : Pairing F V) (L R : Plan F Q V) (f g : V → I → C)
variable {Z D : Type} [Fintype D] (S : Synchronous Z D) (l r : Q → Z) (u w : Q → D → I)
    {a b : Fine Q V} {m n : D}

omit [Fintype I] [Fintype C] in
/-- Supported outcomes pass every ordered pair of prompt roles (sec:packed). -/
theorem all_pairs (bl : Blocks L) (br : Blocks R) (good : Accurate L R f g S l r u w)
    (i : AKey) (j : BKey) (h : overlapAt G p L R i j a b)
    (q : S.corr (choose R l r i a) (choose L r l j b) m n ≠ 0) :
    pass G p L R f g u w i j a b m n := by
  cases i <;> cases j
  · exact dataBoth G p L R f g S l r u w good h q
  · unfold pass
    exact cell12 G p L R f g _ _ h
  · unfold pass
    exact cell13 G p L R f g _ _ h
  · exact dataRight G p L R f g S r u w h q
  · rfl
  · rfl
  · unfold pass
    exact cell21 G p L R f g _ _ h
  · rfl
  · unfold pass
    exact cell23 G p L R f g _ _ h
  · rfl
  · rfl
  · rename_i t
    unfold pass
    exact blockA G p L R f g _ _ bl t h
  · rename_i t
    unfold pass
    exact cell31 G p L R f g _ _ t h
  · rename_i t
    unfold pass
    exact cell32 G p L R f g _ _ t h
  · rename_i t _y
    unfold pass
    exact cell33 G p L R f g _ _ t h
  · rfl
  · rfl
  · rfl
  · exact dataLeft G p L R f g S l u w h q
  · rfl
  · rfl
  · rfl
  · unfold pass
    exact mirrorA G p L R f g _ _ h
  · rename_i t
    unfold pass
    exact refA G p L R f g _ _ t h
  · rfl
  · rfl
  · rfl
  · unfold pass
    exact mirrorB G p L R f g _ _ h
  · rfl
  · rfl
  · rfl
  · rename_i t
    unfold pass
    exact blockB G p L R f g _ _ br t h
  · rfl
  · rename_i t
    unfold pass
    exact refB G p L R f g _ _ t h
  · rfl
  · rfl

#print axioms all_pairs
end MIPStar.GapFormal.ScalePrice.StagePlay
