import Connes.GapFormal.Weyl
import Connes.GapFormal.Layout

/-! Dinur/paper/squaremeasure.tex. The six kinds of honest prompt.
Cross signs of row three cancel by isotropy, those of column three by doubling. -/
noncomputable section
namespace MIPStar.GapFormal.Square
open MIPStar.Connes.Dinur Bridge BridgePath Affine
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

variable {m K n : ℕ} [NeZero K] {H : Type}

/-- Put a mask on the first register only (sec:square). -/
def oneReg (m : ℕ) : Bits m →+ Pair m where
  toFun u := (u,0)
  map_zero' := rfl
  map_add' _ _ := Prod.ext rfl (add_zero _).symm

/-- Put a mask on the second register only (sec:square). -/
def twoReg (m : ℕ) : Bits m →+ Pair m where
  toFun u := (0,u)
  map_zero' := rfl
  map_add' _ _ := Prod.ext (add_zero _).symm rfl

/-- Apply one mask to both registers (sec:square). -/
def doubleReg (m : ℕ) : Bits m →+ Pair m where
  toFun u := (u,u)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- A first-register mask pairs trivially with a second-register mask (sec:square). -/
lemma separate₁ (u v : Bits m) : (pairing m).bit (oneReg m u) (twoReg m v) = false := by
  change ((dot m).bit u 0 ^^ (dot m).bit 0 v) = _
  rw [(dot m).zero_left,(dot m).zero_right]; rfl

/-- A second-register mask pairs trivially with a first-register mask (sec:square). -/
lemma separate₂ (u v : Bits m) : (pairing m).bit (twoReg m u) (oneReg m v) = false := by
  change ((dot m).bit 0 v ^^ (dot m).bit u 0) = _
  rw [(dot m).zero_left,(dot m).zero_right]; rfl

/-- Z on the first and second register respectively (sec:square). -/
def top (m : ℕ) : Prompt m (Pair m) :=
  prompt (oneReg m) 0 (twoReg m) 0 (fun _ _ => (pairing m).zero_right _)
    (fun _ _ => (pairing m).zero_right _)
    (fun _ _ => ((pairing m).zero_right _).trans ((pairing m).zero_right _).symm)

/-- X on the second and first register respectively (sec:square). -/
def middle (m : ℕ) : Prompt m (Pair m) :=
  prompt 0 (twoReg m) 0 (oneReg m) (fun _ _ => (pairing m).zero_left _)
    (fun _ _ => (pairing m).zero_left _)
    (fun _ _ => ((pairing m).zero_left _).trans ((pairing m).zero_left _).symm)

/-- Column 1 (sec:square). -/
def west (m : ℕ) : Prompt m (Pair m) :=
  prompt (oneReg m) 0 0 (twoReg m) (fun _ _ => (pairing m).zero_right _)
    (fun _ _ => (pairing m).zero_left _)
    (fun u v => ((pairing m).zero_left _).trans (separate₁ u v).symm)

/-- Column 2 (sec:square). -/
def center (m : ℕ) : Prompt m (Pair m) :=
  prompt (twoReg m) 0 0 (oneReg m) (fun _ _ => (pairing m).zero_right _)
    (fun _ _ => (pairing m).zero_left _)
    (fun u v => ((pairing m).zero_left _).trans (separate₂ u v).symm)

/-- Column 3 (sec:square). -/
def east (m : ℕ) : Prompt m (Pair m) :=
  prompt (doubleReg m) 0 0 (doubleReg m) (fun _ _ => (pairing m).zero_right _)
    (fun _ _ => (pairing m).zero_left _)
    (fun u v => ((pairing m).zero_left _).trans (Bool.xor_self ((dot m).bit u v)).symm)

variable (W : Family m K n)

/-- The two commuting representations on the parameterized subspace (sec:square). -/
def bottom (z : Labels K) : Prompt m (Pair m) :=
  let p := W.charts.geometry.left z
  let q := W.charts.geometry.right z
  prompt ((oneReg m).comp p) ((twoReg m).comp q) ((twoReg m).comp p) ((oneReg m).comp q)
    (fun u v => separate₁ (p u) (q v)) (fun u v => separate₂ (p u) (q v))
    (by
      intro u v
      change ((dot m).bit 0 0 ^^ (dot m).bit (p v) (q u)) =
        ((dot m).bit (p u) (q v) ^^ (dot m).bit 0 0)
      rw [(dot m).zero_left, Bool.false_xor, Bool.xor_false]
      exact W.charts.geometry.symmetric z v u)

/-- Add a possible fourth prompt without changing the ordinary three (sec:square). -/
def row (P : H → Prompt m (Pair m)) : Row H (Labels K) → Prompt m (Pair m)
  | .inl (.inl false) => top m
  | .inl (.inl true) => middle m
  | .inr z => bottom W z
  | .inl (.inr i) => P i

/-- Choose the column measurement, including any auxiliary prompt (sec:square). -/
def column (P : H → Prompt m (Pair m)) : Col H → Prompt m (Pair m)
  | .inr false => west m
  | .inr true => center m
  | .inl (.inl _) => east m
  | .inl (.inr i) => P i

#print axioms bottom
#print axioms row
#print axioms column
end MIPStar.GapFormal.Square
