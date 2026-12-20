import Connes.GapFormal.FolioWeyl

/-! costfree.tex. The six commuting lists for the field incidence planes. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Bell
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open Incidence (Pairing Plane Design Label)
open Square (Action same_sign)
open Matrix Finset
open scoped MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F V : Type} [Field F] [CharP F 2] [AddCommGroup V] [Module F V]
    [Fintype V] [DecidableEq V] (p : Pairing F V)

/-- Embed a vector in the first register (sec:freegame). -/
def oneReg : V →+ (V × V) where
  toFun u := (u,0)
  map_zero' := rfl
  map_add' _ _ := Prod.ext rfl (add_zero _).symm

/-- Embed a vector in the second register (sec:freegame). -/
def twoReg : V →+ (V × V) where
  toFun u := (0,u)
  map_zero' := rfl
  map_add' _ _ := Prod.ext (add_zero _).symm rfl

/-- Use the same vector in both registers (sec:freegame). -/
def doubleReg : V →+ (V × V) where
  toFun u := (u,u)
  map_zero' := rfl
  map_add' _ _ := rfl

omit [Fintype V] [DecidableEq V] in
/-- First and second register vectors have trivial pairing (sec:freegame). -/
lemma separate₁ (u v : V) : (pairing p).bit (oneReg u) (twoReg v) = false := by
  change (p.twist.bit u 0 ^^ p.twist.bit 0 v) = _
  rw [p.twist.zero_left,p.twist.zero_right]; rfl

omit [Fintype V] [DecidableEq V] in
/-- The reverse pairing between separate registers is also trivial (sec:freegame). -/
lemma separate₂ (u v : V) : (pairing p).bit (twoReg u) (oneReg v) = false := by
  change (p.twist.bit 0 v ^^ p.twist.bit u 0) = _
  rw [p.twist.zero_left,p.twist.zero_right]; rfl

/-- Z on the first and second register respectively (sec:freegame). -/
def top (p : Pairing F V) : Prompt p (V × V) :=
  prompt p oneReg 0 twoReg 0 (fun _ _ => (pairing p).zero_right _)
    (fun _ _ => (pairing p).zero_right _)
    (fun _ _ => ((pairing p).zero_right _).trans ((pairing p).zero_right _).symm)

/-- X on the second and first register respectively (sec:freegame). -/
def middle (p : Pairing F V) : Prompt p (V × V) :=
  prompt p 0 twoReg 0 oneReg (fun _ _ => (pairing p).zero_left _)
    (fun _ _ => (pairing p).zero_left _)
    (fun _ _ => ((pairing p).zero_left _).trans ((pairing p).zero_left _).symm)

/-- Column 1 (sec:freegame). -/
def west (p : Pairing F V) : Prompt p (V × V) :=
  prompt p oneReg 0 0 twoReg (fun _ _ => (pairing p).zero_right _)
    (fun _ _ => (pairing p).zero_left _)
    (fun u v => ((pairing p).zero_left _).trans (separate₁ p u v).symm)

/-- Column 2 (sec:freegame). -/
def center (p : Pairing F V) : Prompt p (V × V) :=
  prompt p twoReg 0 0 oneReg (fun _ _ => (pairing p).zero_right _)
    (fun _ _ => (pairing p).zero_left _)
    (fun u v => ((pairing p).zero_left _).trans (separate₂ p u v).symm)

/-- Column 3 (sec:freegame). -/
def east (p : Pairing F V) : Prompt p (V × V) :=
  prompt p doubleReg 0 0 doubleReg (fun _ _ => (pairing p).zero_right _)
    (fun _ _ => (pairing p).zero_left _)
    (fun u v => ((pairing p).zero_left _).trans (Bool.xor_self (p.twist.bit u v)).symm)


/-- The two commuting representations on the parameterized subspace (sec:freegame). -/
def bottom (S : Plane p) : Prompt p (V × V) :=
  let α := S.u.toAddMonoidHom
  let q := S.w.toAddMonoidHom
  prompt p (oneReg.comp α) (twoReg.comp q) (twoReg.comp α) (oneReg.comp q)
    (fun u v => separate₁ p (α u) (q v)) (fun u v => separate₂ p (α u) (q v))
    (by
      intro u v
      change (p.twist.bit 0 0 ^^ p.twist.bit (α v) (q u)) =
        (p.twist.bit (α u) (q v) ^^ p.twist.bit 0 0)
      rw [p.twist.zero_left, Bool.false_xor, Bool.xor_false]
      exact S.compatible v u)

#print axioms top
#print axioms west
#print axioms east
#print axioms bottom
end MIPStar.GapFormal.ScalePrice.Bell
