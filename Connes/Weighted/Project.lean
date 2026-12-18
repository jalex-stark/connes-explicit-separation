module

public import Connes.Weighted.Tuple

@[expose] public section
/-! Rank-normalized extraction for arbitrary dyadic tolerances. -/
namespace MIPStar.Connes.Weighted

open ThomGame.Analysis Crown Matrix FiveSharp
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d n m : ℕ} [NeZero d] {P : CMatrix d} {B : Base d}

theorem project (hp : IsStarProjection P) (hpos : 0 < hsNorm P) (hm : m ≤ n)
    (hg : ∀ i, disp (B.G i) P ≤ budget (n+6) (hsNorm P))
    (hz : disp B.z P ≤ budget (m+6) (hsNorm P))
    (ht : Passed P (budget (n+6) (hsNorm P)) (targetTest B)) :
    ∃ k : ℕ, NeZero k ∧ ∃ U : Six k, U.Inputs (tiny n) (tiny m) := by
  have hne : P ≠ 0 := fun h => hpos.ne' (by rw [h,hsNorm_zero])
  letI := Cut.rank_ne_zero hp hne
  have hi : IsStarProjection (1 : CMatrix P.rank) := IsStarProjection.one (R := CMatrix P.rank)
  have hr : (1 : CMatrix P.rank).rank = P.rank := by rw [rank_one,Fintype.card_fin]
  obtain ⟨F,hFi,hFf⟩ := exists_matrixPartialIsometry_of_rank_eq hi hp hr
  have f (i : Fin 9) := lift_one (x:=B.G i) (α:=tiny (n+6)) hp hFi hFf (hg i)
  obtain ⟨a,ha⟩ := f 0
  obtain ⟨b,hb⟩ := f 1
  obtain ⟨c,hc⟩ := f 2
  obtain ⟨r,hr⟩ := f 5
  obtain ⟨t,hτ⟩ := f 6
  obtain ⟨z,hz'⟩ := lift_one (x:=B.z) (α:=tiny (m+6)) hp hFi hFf hz
  let U : Six P.rank := ⟨a,b,c,r,t,z⟩
  have h : Coupled B P F U (tiny (n+6)) (tiny (m+6)) :=
    ⟨hp,hFi,hFf,ht,ha,hb,hc,hr,hτ,hz'⟩
  have hv := h.inputs (tiny_pos _).le (tiny_anti (by omega))
  rw [show (64:ℝ) = 2^6 by norm_num,tiny_shift,tiny_shift] at hv
  exact ⟨P.rank,inferInstance,U,hv⟩

#print axioms project
end MIPStar.Connes.Weighted
