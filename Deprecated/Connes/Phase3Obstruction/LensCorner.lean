import Deprecated.Connes.Phase3Obstruction.LensStrong

/-! Apply the polar comparisons to the terminal projection.
All five relevant displacements share the same squared budget. -/
namespace MIPStar.Connes.Phase3Obstruction.Lens
open AltPort Crown Weighted FiveSharp Matrix ConnesSeven Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000

variable {d : ℕ} [NeZero d] {P : CMatrix d} {B : Base d} {r s : ℝ}

theorem corner (hp : IsStarProjection P) (hpos : 0 < hsNorm P)
    (hr : 0 ≤ r) (hs : r ≤ s)
    (hg : 6*Real.sqrt (cost B.G P) ≤ r * hsNorm P)
    (hz : disp B.z P ≤ s * hsNorm P)
    (ht : Passed P (r/100 * hsNorm P) (targetTest B)) :
    ∃ k : ℕ, NeZero k ∧ ∃ U : Six k, U.Inputs (12*r) (64*s) := by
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
  have a : disp B.r P^2 + (disp B.t P^2 + (disp B.c P^2 +
      (disp B.a P^2 + disp B.b P^2))) ≤ 36*cost B.G P := by
    have e := sum_le_sum_of_subset_of_nonneg
      (subset_univ ({5,6,2,0,1} : Finset (Fin 9)))
      (f:=fun i => disp (B.G i) P ^ 2) (fun _ _ _ => sq_nonneg _)
    rw [cost_sum,sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),
      sum_pair (by decide)] at e
    norm_num only [Nat.cast_ofNat,show (4:ℝ)*9=36 by norm_num] at e
    exact e
  have h : (u B.r)^2+(u B.t)^2+(u B.c)^2+(u B.a)^2+(u B.b)^2 ≤ r^2 := by
    unfold u
    simp only [div_pow, ← add_div]
    apply (div_le_iff₀ (by positivity)).mpr
    have e := pow_le_pow_left₀ (show (0:ℝ) ≤ 6*Real.sqrt (cost B.G P) by positivity) hg 2
    rw [mul_pow,Real.sq_sqrt (cost_pos _ _),mul_pow] at e
    linarith only [a,e]
  obtain ⟨a,ha⟩ := g B.a
  obtain ⟨b,hb⟩ := g B.b
  obtain ⟨c,hc⟩ := g B.c
  obtain ⟨R,hrot⟩ := g B.r
  obtain ⟨t,hτ⟩ := g B.t
  obtain ⟨z,hz'⟩ := lift_one hp hFi hFf hz
  let U : Six P.rank := ⟨a,b,c,R,t,z⟩
  exact ⟨P.rank,inferInstance,U,assembled (U:=U) (B:=B) hrot hτ hc ha hb hz' hr hs h ht⟩

#print axioms corner
end MIPStar.Connes.Phase3Obstruction.Lens
