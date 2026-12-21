import Deprecated.Connes.Phase3Obstruction.Ends

/-!
Refine the telescoping argument of Weighted/Tuple and Weighted/Project.
The longest equation has 26 occurrences of the rotation and 17 of t.
Their *joint* displacement is bounded by the coordinate energy. This
costs at most 32 units before adding the one unit for the original test.
-/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Weighted FiveSharp Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

variable {d : ℕ} [NeZero d] {B : Base d} {P : CMatrix d} {r s α β : ℝ}

section
variable {F : Matrix (Fin d) (Fin P.rank) ℂ} {U : Six P.rank} [NeZero P.rank]
    (h : Coupled B P F U r s) (rot : Lift F B.r U.r α) (t : Lift F B.t U.t β)
    (hpair : 26*α + 17*β ≤ 32*r)
include h rot t hpair
theorem strongFine (hr : 0 ≤ r) : U.Strong (33*r) := by
  have d1 := h.rot.ad h.c
  have e := h.rot.inv.ad h.c
  have u := h.rot.ad h.t
  have u' := rot.ad t
  have v' := rot.inv.ad t
  have p := h.t.ck u
  have p' := t.ck u'
  have q := u'.ck v'
  constructor
  · exact h.trivial (h.a.pow 19) (h.tests 0) (by norm_num; linarith only [hr])
  · exact h.trivial (h.b.pow 19) (h.tests 1) (by norm_num; linarith only [hr])
  · exact h.trivial (h.c.pow 19) (h.tests 2) (by norm_num; linarith only [hr])
  · exact h.trivial (h.rot.pow 3) (h.tests 3) (by norm_num; linarith only [hr])
  · exact h.trivial (h.rot.ck h.a) (h.tests 4) (by linarith only [hr])
  · exact h.trivial (h.rot.ck h.b) (h.tests 5) (by linarith only [hr])
  · exact h.trivial (h.c.ck d1) (h.tests 6) (by linarith only [hr])
  · exact h.trivial ((h.a.ck h.b).ck h.a) (h.tests 7) (by linarith only [hr])
  · exact h.trivial ((h.a.ck h.b).ck h.b) (h.tests 8) (by linarith only [hr])
  · exact h.trivial ((h.c.ck h.a).ck h.a) (h.tests 9) (by linarith only [hr])
  · exact h.trivial ((h.c.ck h.a).ck h.c) (h.tests 10) (by linarith only [hr])
  · exact h.trivial ((h.b.ck h.c).ck h.c) (h.tests 11) (by linarith only [hr])
  · exact h.trivial ((h.b.ck h.c).ck h.b) (h.tests 12) (by linarith only [hr])
  · exact h.trivial (h.t.ck p) (h.tests 13) (by linarith only [hr])
  · exact h.trivial (u.ck p) (h.tests 14) (by linarith only [hr])
  · exact h.test (q.ck p') u' (h.tests 15) (by linarith only [hpair])
  · exact h.trivial (h.t.ck h.a) (h.tests 16) (by linarith only [hr])
  · exact h.trivial (h.t.ck h.b) (h.tests 17) (by linarith only [hr])
  · exact h.trivial (h.t.ck h.c) (h.tests 18) (by linarith only [hr])
  · exact h.trivial (h.t.ck e) (h.tests 19) (by linarith only [hr])
  · exact h.test (h.t.ad d1) ((h.c.ck h.a).ck (h.b.ck d1)) (h.tests 20)
      (by linarith only [hr])

theorem inputsFine (hr : 0 ≤ r) (hs : r ≤ s) : U.Inputs (33*r) (64*s) := by
  refine ⟨⟨strongFine h rot t hpair hr,?_,?_,?_,?_⟩,?_⟩
  · exact h.trivial (h.z.ck h.a) (h.tests 21) (by linarith only [hr,hs])
  · exact h.trivial (h.z.ck h.b) (h.tests 22) (by linarith only [hr,hs])
  · exact h.trivial (h.z.ck h.c) (h.tests 23) (by linarith only [hr,hs])
  · exact h.trivial (h.z.ck h.rot) (h.tests 24) (by linarith only [hr,hs])
  · have l := h.t.ad h.z
    have g := (h.rot.ad h.c).ad l
    exact h.test (g.ck l) (Lift.neg _) (h.tests 25) (by linarith only [hr,hs])

end

theorem jointDisp (B : Base d) (P : CMatrix d) :
    26*disp B.r P + 17*disp B.t P ≤ 32 * (6*Real.sqrt (cost B.G P)) := by
  have h : disp B.r P ^ 2 + disp B.t P ^ 2 ≤ 36 * cost B.G P := by
    have ht := sum_le_sum_of_subset_of_nonneg
      (subset_univ ({5,6} : Finset (Fin 9)))
      (f:=fun i => disp (B.G i) P ^ 2) (fun _ _ _ => sq_nonneg _)
    rw [cost_sum,sum_pair (by decide)] at ht
    norm_num only [Nat.cast_ofNat,show (4:ℝ)*9=36 by norm_num] at ht
    exact ht
  apply (sq_le_sq₀ (by have := disp_pos B.r P; have := disp_pos B.t P; positivity)
    (by positivity)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt (cost_pos _ _)]
  linarith only [h,sq_nonneg (17*disp B.r P - 26*disp B.t P),cost_pos B.G P]

theorem projectFine (hp : IsStarProjection P) (hpos : 0 < hsNorm P)
    (hr : 0 ≤ r) (hs : r ≤ s)
    (hg : 6*Real.sqrt (cost B.G P) ≤ r * hsNorm P)
    (hz : disp B.z P ≤ s * hsNorm P)
    (ht : Passed P (r * hsNorm P) (targetTest B)) :
    ∃ k : ℕ, NeZero k ∧ ∃ U : Six k, U.Inputs (33*r) (64*s) := by
  have hne : P ≠ 0 := fun h => hpos.ne' (by rw [h,hsNorm_zero])
  letI := Cut.rank_ne_zero hp hne
  have hi : IsStarProjection (1 : CMatrix P.rank) := IsStarProjection.one (R := CMatrix P.rank)
  have hR : (1 : CMatrix P.rank).rank = P.rank := by rw [rank_one,Fintype.card_fin]
  obtain ⟨F,hFi,hFf⟩ := exists_matrixPartialIsometry_of_rank_eq hi hp hR
  have f (i : Fin 9) := lift_one (x:=B.G i) (α:=r) hp hFi hFf
    ((disp_le_sqrt B.G P i (k:=6) (by norm_num) (by norm_num)).trans hg)
  obtain ⟨a,ha⟩ := f 0
  obtain ⟨b,hb⟩ := f 1
  obtain ⟨c,hc⟩ := f 2
  let x := disp B.r P / hsNorm P
  let y := disp B.t P / hsNorm P
  have hx : x ≤ r := (div_le_iff₀ hpos).mpr
    ((disp_le_sqrt B.G P 5 (k:=6) (by norm_num) (by norm_num)).trans hg)
  have hy : y ≤ r := (div_le_iff₀ hpos).mpr
    ((disp_le_sqrt B.G P 6 (k:=6) (by norm_num) (by norm_num)).trans hg)
  have hpair : 26*x + 17*y ≤ 32*r := by
    unfold x y
    rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_le_iff₀ hpos,mul_assoc]
    exact (jointDisp B P).trans (mul_le_mul_of_nonneg_left hg (by norm_num))
  obtain ⟨R,hrot⟩ := lift_one (x:=B.r) (α:=x) hp hFi hFf (by
    unfold x; rw [div_mul_cancel₀ _ hpos.ne'])
  obtain ⟨t,hτ⟩ := lift_one (x:=B.t) (α:=y) hp hFi hFf (by
    unfold y; rw [div_mul_cancel₀ _ hpos.ne'])
  obtain ⟨z,hz'⟩ := lift_one hp hFi hFf hz
  let U : Six P.rank := ⟨a,b,c,R,t,z⟩
  have h : Coupled B P F U r s :=
    ⟨hp,hFi,hFf,ht,ha,hb,hc,hrot.mono hx,hτ.mono hy,hz'⟩
  exact ⟨P.rank,inferInstance,U,inputsFine h hrot hτ hpair hr hs⟩

#print axioms projectFine
end MIPStar.Connes.Phase3Obstruction
