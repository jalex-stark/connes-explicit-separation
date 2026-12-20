import Connes.GapFormal.FirstCheck

/-! costfirst.tex. The grid product is both a selector and interpolation kernel. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First
open Signal (Draw)
open Wire Finset SumTest Power
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
local notation "Par" => (Draw.uniform F)
local notation "↑₂" => (algebraMap (ZMod 2) F)


section
omit [Fintype F] [Algebra (ZMod 2) F] [CharP F 2]

/-- Product of the cubic selectors in all 153 coordinates (sec:intermediate). -/
def mark (a z : Wide.V F) := ∏ i, (1+(a i+z i)^3)

/-- Exchanging the two arguments preserves the product (sec:intermediate). -/
lemma symm (x y : Wide.V F) : mark x y = mark y x := by
  simp only [mark,add_comm (x _)]

/-- The selector product has degree at most 459 on affine lines (sec:intermediate). -/
lemma mark_path (a : Wide.V F) (z : F → Wide.V F)
    (h : ∀ i, Degree 1 (fun t => z t i)) :
    Degree 459 (fun t => mark a (z t)) := by
  have i := prod_all (fun i : Fin 153 => fun t => 1+(a i+z t i)^3) (n:=3)
    (fun i => (Degree.const 3 _).add (((Degree.const 1 _).add (h i)).pow 3))
  rw [Fintype.card_fin] at i
  exact i

/-- Its individual degree is at most three (sec:intermediate). -/
lemma mark_small (a : Wide.V F) : Individual 3 (mark a) := by
  intro j z
  let k := ∏ i ∈ univ.erase j, (1+(a i+z i)^3)
  have h (t : F) : mark a (Function.update z j t) = (1+(a j+t)^3)*k := by
    rw [mark,← mul_prod_erase _ _ (mem_univ j),Function.update_self]
    exact congrArg _ (prod_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1])
  simp_rw [h]
  exact ((Degree.const 3 1).add (((Degree.const 1 (a j)).add Degree.identity).pow 3)).mul
    (Degree.const 0 k)

end
variable (r : Root F)
omit [Fintype F] in

/-- On the embedded grid the product selects a single cell array (sec:intermediate). -/
lemma select (x y : Cells) : mark (grid r x) (grid r y) = if x = y then 1 else 0 := by
  simp only [mark,grid,r.select]
  split
  next h => subst x; simp
  next h =>
    obtain ⟨i,k⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (if_neg k)

#print axioms mark_path
#print axioms mark_small
#print axioms select
end MIPStar.GapFormal.ScalePrice.First
