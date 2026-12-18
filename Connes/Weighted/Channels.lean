module

public import Connes.Weighted.Local

@[expose] public section
/-! All intermediate maps are positive unital contractions. Work with
linear maps to sum price functionals before selecting a corner. -/
namespace MIPStar.Connes.Weighted

open ThomGame.Analysis Crown
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

abbrev Chan (d : ℕ) := Module.End ℂ (CMatrix d)

variable {d h n : ℕ} {F G : Chan d}

structure Sound (F : Chan d) : Prop where
  pos : ∀ {X}, 0 ≤ X → 0 ≤ F X
  one : F 1 = 1
  hs : ∀ X, hsNorm (F X) ≤ hsNorm X

theorem Sound.mono (f : Sound F) : Monotone F := by
  intro X Y h
  have z := f.pos (sub_nonneg.mpr h)
  rw [map_sub, sub_nonneg] at z
  exact z

theorem Sound.le_one (f : Sound F) {X} (hx : X ≤ 1) : F X ≤ 1 :=
  (f.mono hx).trans_eq f.one

theorem Sound.mult (f : Sound F) (g : Sound G) : Sound (F*G) :=
  ⟨fun h => f.pos (g.pos h), by rw [Module.End.mul_apply, g.one, f.one],
    fun X => (f.hs (G X)).trans (g.hs X)⟩

theorem Sound.pow (f : Sound F) (k : ℕ) : Sound (F^k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact ⟨fun h => h, rfl, fun _ => le_rfl⟩
  | succ k ih => rw [pow_succ]; exact ih.mult f

theorem sound_heat [NeZero d] [NeZero h] (U : Fin h → UnitaryMatrix d) (n : ℕ) :
    Sound (heat U n) :=
  Sound.pow (F := matrixLazyMarkov U)
    ⟨fun hx => matrixLazyMarkov_nonneg U _ hx, matrixLazyMarkov_one U, matrixLazyMarkov_hsNorm_le U⟩ n

theorem sound_rotate (r : UnitaryMatrix d) : Sound (rotateMap r) := by
  refine ⟨?_, ?_, rotate_hs r⟩
  · intro X hx
    rw [rotate_eq]
    exact smul_nonneg (by norm_num) (add_nonneg
      (add_nonneg hx (star_right_conjugate_nonneg hx r.val))
      (star_right_conjugate_nonneg hx r⁻¹.val))
  · rw [rotate_eq, act, act, matrixUnitaryConjugation_one, matrixUnitaryConjugation_one]
    module

def mid (B : Base d) (n : ℕ) : Chan d := rotateMap B.r * heat B.shears n

def block (B : Base d) (n : ℕ) : Chan d := heat B.powers n * mid B n

theorem mid_eq (B : Base d) (n : ℕ) (X : CMatrix d) : mid B n X = B.middle n X := rfl

theorem block_eq (B : Base d) (n : ℕ) (X : CMatrix d) :
    block B n X = B.smooth n X := rfl

theorem sound_mid [NeZero d] (B : Base d) (n : ℕ) : Sound (mid B n) :=
  (sound_rotate _).mult (sound_heat _ _)

theorem sound_block [NeZero d] (B : Base d) (n : ℕ) : Sound (block B n) :=
  (sound_heat _ _).mult (sound_mid B n)

abbrev Track (n : ℕ) := Fin 3 × Fin (n+1)

def track (B : Base d) (p : Track n) : Chan d :=
  match p.1 with
  | 0 => heat B.shears p.2.val
  | 1 => heat B.powers p.2.val
  | _ => heat B.powers p.2.val * mid B n

theorem sound_track [NeZero d] (B : Base d) (p : Track n) : Sound (track B p) := by
  rcases p with ⟨i,j⟩
  fin_cases i
  · exact sound_heat B.shears j.val
  · exact sound_heat B.powers j.val
  · exact (sound_heat B.powers j.val).mult (sound_mid B n)

theorem track_zero (B : Base d) (n : ℕ) (X : CMatrix d) :
    track (n:=n) B (0,0) X = X := by
  change (matrixLazyMarkov B.shears ^ 0) X = X
  rw [pow_zero, Module.End.one_apply]

#print axioms sound_block
#print axioms sound_track
end
end MIPStar.Connes.Weighted
