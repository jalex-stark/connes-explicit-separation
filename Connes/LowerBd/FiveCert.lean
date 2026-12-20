import Connes.LowerBd.FiveTrees

/-!
# The verified five-question certificate

This last integer check uses only the block identities in FiveTrees.lean.
The interpretation as a game inequality is in the subsequent files.
-/

namespace MIPStar.LowerBd.Five
open Data
noncomputable section

/-- Column blocks for the five integer squares. -/
def squares : List (List Column) :=
  [cols0, cols1, cols2, cols3, cols4, cols5, cols6, cols7]

/-- The 274 parity identities grouped for checking. -/
def shifts : List (List Entry) :=
  [rels0, rels1, rels2, rels3, rels4, rels5, rels6, rels7,
    rels8, rels9, rels10, rels11, rels12, rels13, rels14, rels15,
    rels16, rels17]

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem shift_parity : shifts.flatten.all (fun t => oddWord t.1) = true := by
  decide +kernel

theorem shift_weight : weight shifts.flatten = 195894518630677786 := by
  decide +kernel

/-- The signed constant plus the entire absolute remainder is strictly negative. -/
theorem coefficient_check :
    ((triangle squares).plus (offsets shifts)).cap = -109982013826212 := by
  simp only [squares, shifts, triangle, band, offsets,
    g00_eq, g01_eq, g02_eq, g03_eq, g04_eq, g05_eq, g06_eq, g07_eq,
    g11_eq, g12_eq, g13_eq, g14_eq, g15_eq, g16_eq, g17_eq, g22_eq,
    g23_eq, g24_eq, g25_eq, g26_eq, g27_eq, g33_eq, g34_eq, g35_eq,
    g36_eq, g37_eq, g44_eq, g45_eq, g46_eq, g47_eq, g55_eq, g56_eq,
    g57_eq, g66_eq, g67_eq, g77_eq, r0_eq, r1_eq, r2_eq, r3_eq,
    r4_eq, r5_eq, r6_eq, r7_eq, r8_eq, r9_eq, r10_eq, r11_eq,
    r12_eq, r13_eq, r14_eq, r15_eq, r16_eq, r17_eq]
  decide +kernel

/-- Conclusion of the integer calculation, valid for every admissible moment functional. -/
theorem certificate {m : Word → ℝ} {E : ℝ} (h : Bounds m E) (he : 0 ≤ E) :
    m [] ≤ 2000 * E :=
  h.blocks squares shifts shift_parity (by rw [shift_weight]; norm_num)
    (by rw [coefficient_check]; norm_num) he

end
end MIPStar.LowerBd.Five
