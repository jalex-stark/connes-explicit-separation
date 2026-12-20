import Connes.Dinur.BridgePath.Chord

/-! Seven right products, using the alternate vector only for steps 2, 3, 4. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgePath
open MIPStar.Connes.Dinur.Bridge MIPStar.Connes.Dinur.BridgeJoin
open Matrix
open scoped MatrixOrder Kronecker ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The costs in path order. The two copies of the move cost bracket h,g,i. -/
def bill (move b h g i e f c : ℝ) : ℝ :=
  b + (move + (h + (g + (i + (move + (e + (f + c)))))))

/-- Right-multiply the successive prefixes by seven joint parity operators.
Only the first six new factors need be isometries for this inequality. -/
theorem walk (U B H G I E F C : Op ι)
    (hu : Uᴴ * U = 1) (hb : Bᴴ * B = 1) (hh : Hᴴ * H = 1) (hg : Gᴴ * G = 1)
    (hi : Iᴴ * I = 1) (he : Eᴴ * E = 1) (hf : Fᴴ * F = 1) (x y : ι → ℂ) :
    chord (U *ᵥ x) ((U * B * H * G * I * E * F * C) *ᵥ x) ≤
      bill (chord x y) (chord x (B *ᵥ x)) (chord y (H *ᵥ y)) (chord y (G *ᵥ y))
        (chord y (I *ᵥ y)) (chord x (E *ᵥ x)) (chord x (F *ᵥ x)) (chord x (C *ᵥ x)) := by
  have u1 := unit_mul hu hb
  have u2 := unit_mul u1 hh
  have u3 := unit_mul u2 hg
  have u4 := unit_mul u3 hi
  have u5 := unit_mul u4 he
  have u6 := unit_mul u5 hf
  unfold bill
  refine (prepend_step hu B x _).trans (add_le_add le_rfl ?_)
  refine (prepend_move u1 x y _).trans (add_le_add le_rfl ?_)
  refine (prepend_step u1 H y _).trans (add_le_add le_rfl ?_)
  refine (prepend_step u2 G y _).trans (add_le_add le_rfl ?_)
  refine (prepend_step u3 I y _).trans (add_le_add le_rfl ?_)
  refine (prepend_move u4 y x _).trans (add_le_add (chord_symm y x).le ?_)
  refine (prepend_step u4 E x _).trans (add_le_add le_rfl ?_)
  refine (prepend_step u5 F x _).trans (add_le_add le_rfl ?_)
  have h := chord_unit u6 x (C *ᵥ x)
  rw [mulVec_mulVec] at h
  exact h.le

#print axioms walk
end MIPStar.Connes.Dinur.BridgePath
