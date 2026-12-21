import Connes.Cut.Telescope
import Deprecated.Connes.Cut.Count

/-! Declarations formerly in `Connes.Cut.Telescope` that no main theorem uses. -/

/-! SQUARES §4, telescoping signed words along an arbitrary rectangular map.
The group identity below handles inverses without any self-adjointness assumption. -/

namespace MIPStar.Connes.Cut

open Crown AltPort Matrix

noncomputable section
variable {d n : ℕ}

namespace Cross

variable {F : Matrix (Fin d) (Fin n) ℂ} {x x' : UnitaryMatrix d}
  {y y' : UnitaryMatrix n} {a b : ℝ}

/-- The cost for a single signed occurrence in the walk. -/
theorem signed (h : Cross F x y a) (rev : Bool) :
    Cross F (if rev then x⁻¹ else x) (if rev then y⁻¹ else y) a := by
  cases rev
  · exact h
  · exact h.inv

end Cross

variable {F : Matrix (Fin d) (Fin n) ℂ} {u : Fin 27 → UnitaryMatrix d}
  {v : Fin 27 → UnitaryMatrix n} {g : Fin 27 → ℝ}

theorem cross_fold (h : ∀ j, Cross F (u j) (v j) (g j)) (w : List Token)
    (x : UnitaryMatrix d) (y : UnitaryMatrix n) (a : ℝ) (hxy : Cross F x y a) :
    Cross F (w.foldl (fun z t => z * if t.2 then (u t.1)⁻¹ else u t.1) x)
      (w.foldl (fun z t => z * if t.2 then (v t.1)⁻¹ else v t.1) y) (a + fee g w) := by
  induction w generalizing x y a with
  | nil => simpa only [List.foldl_nil, fee, add_zero] using hxy
  | cons t w ih =>
    rw [List.foldl_cons, List.foldl_cons, fee, ← add_assoc]
    exact ih _ _ _ (hxy.mul ((h t.1).signed t.2))

/-- Left-associated products in the exact order used by Crown.read. -/
theorem cross_read (h : ∀ j, Cross F (u j) (v j) (g j)) (w : List Token) :
    Cross F (Crown.read u w) (Crown.read v w) (fee g w) := by
  simpa only [Crown.read, zero_add] using cross_fold h w 1 1 0 (Cross.one F)

/-- The sign in the target acts by the same scalar in both dimensions. -/
theorem target_commutes (F : Matrix (Fin d) (Fin n) ℂ) (i : Fin 41) :
    (Crown.target (-1 : UnitaryMatrix d) i).val * F =
      F * (Crown.target (-1 : UnitaryMatrix n) i).val := by
  by_cases hi : i = 40
  · rw [Crown.target, Crown.target, if_pos hi, if_pos hi]
    change (-(1 : CMatrix d)) * F = F * (-(1 : CMatrix n))
    simp
  · rw [Crown.target, Crown.target, if_neg hi, if_neg hi]
    change (1 : CMatrix d) * F = F * (1 : CMatrix n)
    simp

theorem cross_residual (h : ∀ j, Cross F (u j) (v j) (g j)) (i : Fin 41) :
    rectHSNorm 1 (F * residual v i) ≤
      fee g (words i) + rectHSNorm 1 (residual u i * F) := by
  have he : F * residual v i =
      (F * (Crown.read v (words i)).val - (Crown.read u (words i)).val * F) + residual u i * F := by
    rw [residual, residual, Matrix.mul_sub, Matrix.sub_mul, target_commutes]
    abel
  rw [he]
  refine (rectHSNorm_add_le _ _ _).trans (add_le_add ?_ le_rfl)
  rw [rectHSNorm_sub_comm]
  exact cross_read h (words i)

#print axioms cross_read
#print axioms target_commutes
#print axioms cross_residual

end
end MIPStar.Connes.Cut
