import Deprecated.Connes.Phase3Obstruction.HaloStrong

/-! Apply the polar comparisons to the terminal projection.
Keep the rotation and shear budget separate from the lamps. -/
namespace MIPStar.Connes.Phase3Obstruction.Halo
open Lens AltPort Crown Weighted FiveSharp Matrix ConnesSeven Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000

variable {d : ℕ} [NeZero d] {P : CMatrix d} {B : Base d} {r s : ℝ}

theorem corner (hp : IsStarProjection P) (hpos : 0 < hsNorm P)
    (hr : 0 ≤ r) (hs : r ≤ s)
    (hg : focus B P ≤ (r * hsNorm P)^2)
    (hz : disp B.z P ≤ s * hsNorm P)
    (ht : Passed P (r * hsNorm P) (targetTest B)) :
    ∃ k : ℕ, NeZero k ∧ ∃ U : Six k, U.Inputs (76/5*r) (64*s) := by
  have hne : P ≠ 0 := fun h => hpos.ne' (by rw [h,hsNorm_zero])
  letI := Cut.rank_ne_zero hp hne
  have hi : IsStarProjection (1 : CMatrix P.rank) := IsStarProjection.one _
  have hR : (1 : CMatrix P.rank).rank = P.rank := by rw [rank_one,Fintype.card_fin]
  obtain ⟨F,hFi,hFf⟩ := exists_matrixPartialIsometry_of_rank_eq hi hp hR
  have f : Frame P F := ⟨hp,hFi,hFf⟩
  let u (x : UnitaryMatrix d) := disp x P / hsNorm P
  have g (x : UnitaryMatrix d) : ∃ y, Match P F x y (u x) (u x^2) := by
    apply polar f (div_nonneg (disp_pos _ _) hpos.le)
    rw [div_mul_cancel₀ _ hpos.ne']
  have a : disp B.c P^2 + (disp B.a P^2 + disp B.b P^2) ≤ 20*cost B.H P := by
    have e := sum_le_sum_of_subset_of_nonneg
      (subset_univ ({2,0,1} : Finset (Fin 5)))
      (f:=fun i => disp (B.H i) P ^ 2) (fun _ _ _ => sq_nonneg _)
    rw [cost_sum,sum_insert (by decide),sum_pair (by decide)] at e
    norm_num only [Nat.cast_ofNat,show (4:ℝ)*5=20 by norm_num] at e
    exact e
  rw [focus,Halo.one,Halo.one,mul_pow] at hg
  have h : 48*(u B.r)^2+(u B.t)^2 ≤ 4*r^2 := by
    unfold u
    simp only [div_pow,←mul_div_assoc,←add_div]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hg,cost_pos B.H P]
  have h₁ : (u B.c)^2+(u B.a)^2+(u B.b)^2 ≤ 5/4*r^2 := by
    unfold u
    simp only [div_pow,←add_div]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hg,a,sq_nonneg (disp B.t P),sq_nonneg (disp B.r P)]
  obtain ⟨a,ha⟩ := g B.a
  obtain ⟨b,hb⟩ := g B.b
  obtain ⟨c,hc⟩ := g B.c
  obtain ⟨R,hrot⟩ := g B.r
  obtain ⟨t,hτ⟩ := g B.t
  obtain ⟨z,hz'⟩ := lift_one hp hFi hFf hz
  let U : Six P.rank := ⟨a,b,c,R,t,z⟩
  exact ⟨P.rank,inferInstance,U,assembled (U:=U) (B:=B) hrot hτ hc ha hb hz' hr hs h h₁ ht⟩

#print axioms corner
end MIPStar.Connes.Phase3Obstruction.Halo
