import Connes.GapFormal.TileMask

/-! costincidence.tex. Cancel the other endpoint before changing the second mask law. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Tile
open Signal (Draw)
open Incidence Incidence.Design
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
variable {F V A B : Type} [Field F] [Fintype F] [CharP F 2]
    [AddCommGroup V] [Module F V] [Fintype V]
local notation "U" => Draw.uniform

variable (D : Design F V) (P : Pairing F V)
variable (L : A → V × V) (R : B → V × V)
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype A] [Fintype B] (S : Board Label A B ι κ) (v : ι × κ → ℂ)
open BridgeJoin (event event_nn event_le)

omit [Field F] [Fintype F] [CharP F 2] [AddCommGroup V] [Module F V] [Fintype V] in
/-- Cancel the opposite endpoint using its unitary action (sec:incidence). -/
lemma cancel (m : BridgePath.Mask A B) :
    S.endpoint v m = chord (((1 : Op ι) ⊗ₖ obs S.col1 m.a') *ᵥ v)
      (BridgePath.joint S.row2 S.col2 m.d (fun b => m.twist ^^ m.d' b) *ᵥ
        ((obs S.row1 m.a ⊗ₖ (1 : Op κ)) *ᵥ v)) := by
  have h := kron_unit (obs_unit S.row2 m.d) (obs_unit S.col2 (fun _ => m.twist))
  rw [Board.endpoint,chord_symm,← chord_unit h]
  have e : sgn m.twist * sgn m.twist = 1 := by cases m.twist <;> norm_num [sgn]
  simp only [mulVec_mulVec,Board.start,Board.finish,BridgePath.joint,← mul_kronecker_mul,
    obs_square,Matrix.one_mul,Matrix.mul_one,obs_twist,obs_const,Matrix.smul_mul,
    smul_smul,e,one_smul]

variable (G : Grid Label V V A B)

/-- Squared endpoint distance with two specified masks (sec:incidence). -/
def cost (x y : V) := S.endpoint v (G.cube P.twist x y) ^ 2

/-- Replace the first mask by a uniform vector conditional on the second (sec:incidence). -/
lemma change_u (j : Index) (a : Fˣ) (w : V) :
    11/27 * (U V).E (fun x => cost P S v G x w) ≤
      (D.left P j a).E (fun x => cost P S v G x w) := by
  simp only [cost,Board.untwist]
  exact compare_chord
    (((1 : Op ι) ⊗ₖ obs S.col2 (fun b => (G.d' b).bit w)) *ᵥ v)
    ((obs S.row2 (fun a => (G.d a).bit w) ⊗ₖ (1 : Op κ)) *ᵥ v)
    S.row1 S.col1 (D.left P j a).w unif (fun x a => (G.a a).bit x)
    (fun x b => P.twist.bit x w ^^ (G.a' b).bit x) (11/27)
    (fun r b => D.first_change P j a _
      ((G.a r).add.xor ((P.twist.left w).xor (G.a' b).add)))

/-- Replace the second mask after averaging the first uniformly (sec:incidence). -/
lemma change_w (x : V) :
    57/100 * (U V).E (cost P S v G x) ≤ D.right.E (cost P S v G x) := by
  change 57/100 * (U V).E (fun y => cost P S v G x y) ≤
    D.right.E (fun y => cost P S v G x y)
  simp only [cost,cancel]
  exact compare_chord
    (((1 : Op ι) ⊗ₖ obs S.col1 (fun b => (G.a' b).bit x)) *ᵥ v)
    ((obs S.row1 (fun a => (G.a a).bit x) ⊗ₖ (1 : Op κ)) *ᵥ v)
    S.row2 S.col2 D.right.w unif (fun y a => (G.d a).bit y)
    (fun y b => P.twist.bit x y ^^ (G.d' b).bit y) (57/100)
    (fun r b => D.second_change P _
      ((G.d r).add.xor ((P.twist.right x).xor (G.d' b).add)))

#print axioms cancel
#print axioms change_u
#print axioms change_w
end MIPStar.GapFormal.ScalePrice.Tile
