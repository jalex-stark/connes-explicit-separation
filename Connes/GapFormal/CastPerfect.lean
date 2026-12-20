import Connes.GapFormal.CastCases

/-! sec:packed. Coupling two seed registers to old synchronous play. -/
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

/-- Couple the entangled fine measurements to the old synchronous correlations (sec:packed). -/
def control := (Square.entangled (list G p L R)).control S id
  (Sum.elim (choose R l r) (choose L r l))

omit [Fintype I] [Fintype C] in
/-- Construct commuting witness data from the supported old summaries (sec:packed). -/
theorem perfect (bl : Blocks L) (br : Blocks R) (good : Accurate L R f g S l r u w) :
    Mirrors (free G p L R f g).V := by
  refine ⟨_,_,_,control G p L R S l r,fun x => .inl x.1,fun y => .inr y.1,
    fun x a => (a.1,choose R u w x.1 a.1 a.2),
    fun y b => (b.1,choose L w u y.1 b.1 b.2),?_⟩
  intro x y a b h
  have q := mul_ne_zero_iff.mp h
  have t : overlapAt G p L R x.1 y.1 a.1 b.1 :=
    Square.bell_support (list G p L R) (x:=.inl x.1) (y:=.inr y.1)
      (a:=a.1) (b:=b.1) q.1
  exact congrArg Bool.not
    (all_pairs G p L R f g S l r u w (a:=a.1) (b:=b.1) (m:=a.2) (n:=b.2)
      bl br good x.1 y.1 t q.2)

omit [Fintype I] [Fintype C] in
/-- Use the old mirrored verifier to obtain the new commuting witness (sec:packed). -/
theorem mirrored (bl : Blocks L) (br : Blocks R) (old : Q → Q → I → I → Bool)
    (hm : Mirrors old) (a : ∀ s i j, old (L.ask s) (R.ask s) i j = true → f s i = g s j) :
    Mirrors (free G p L R f g).V := by
  obtain ⟨Z,D,hD,S,l,r,u,w,h⟩ := hm
  exact perfect G p L R f g S l r u w bl br (fun s i j t => a s _ _ (h _ _ i j t))

#print axioms perfect
#print axioms mirrored
end MIPStar.GapFormal.ScalePrice.StagePlay
