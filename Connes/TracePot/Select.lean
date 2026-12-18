module

public import Connes.TracePot.Potential

@[expose] public section
/-! Sharper mass and energy estimates for the same JointTest path. -/
namespace MIPStar.Connes.TracePot
open JointTest (Joint Approved candidate_of_test)
open ThomGame.Analysis
open Wide (outside family)
open CommonCut (Schedule Route terminal_bound)
open Refine (Channel)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d} {γ β ν η ρ : ℝ}

theorem bounds [NeZero d] {P F : Fin n → CMatrix d} {k : Permit.Allowance d ρ}
    (hpη : 0 < η) (h : ∀ i : Fin n, Wide.Next η U k (Cover.state 0 F i) (P i) (F i)) :
    (∑ i, (normalizedTrace (F i)).re) ≤ 2 ∧
      (∑ i, matrixCoordinateEnergy U (F i)) ≤ 11/5*η := by
  let S := Cover.state 0 F
  have hs (i : ℕ) : 0 ≤ S i :=
    matrixProjectionPartialSum_nonneg le_rfl (matrixExtendFiniteFamily F)
      (matrixExtendFiniteFamily_projection F fun j => (h j).corrected.1) i
  have hi (i : Fin n) : 5/32 * (normalizedTrace (F i)).re ≤
      potential (S (i.val+1)) - potential (S i) := by
    have he : S (i.val+1) = S i + F i := by
      unfold S Cover.state
      rw [matrixProjectionPartialSum_succ,matrixExtendFiniteFamily_apply]
    rw [he]
    exact increment (h i) (hs _)
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
  rw [←Finset.mul_sum,Fin.sum_univ_eq_sum_range (fun k =>
    potential (S (k+1)) - potential (S k)),Finset.sum_range_sub (fun k => potential (S k)),
    show S 0 = 0 from by simp [S],start] at he
  have hm : (∑ i, (normalizedTrace (F i)).re) ≤ 2 := by
    linarith only [he,upper (hs n)]
  have hp := Finset.sum_le_sum (s := Finset.univ) fun i _ => (h i).mass.1
  rw [←Finset.mul_sum] at hp
  have hq : (∑ i, (normalizedTrace (P i)).re) ≤ 11/5 := by linarith only [hm,hp]
  have hu := Finset.sum_le_sum (s := Finset.univ) fun i _ => (h i).corrected.2.2.2.2
  rw [←Finset.mul_sum] at hu
  refine ⟨hm,hu.trans ?_⟩
  rw [mul_comm (11/5:ℝ)]
  exact mul_le_mul_of_nonneg_left hq hpη.le

theorem select [NeZero d] [NeZero h] (c : Channel U β) (sch : Schedule γ β ν η ρ)
    (q : Approved U η ρ) : ∃ n, ∃ a : Route sch U n, Joint a ∧
      (∑ i, (normalizedTrace (a.F i)).re) ≤ 2 ∧
      (∑ i, matrixCoordinateEnergy U (a.F i)) ≤ 11/5*η := by
  obtain ⟨k,hk,hgood⟩ := q
  obtain ⟨n,P,F,hnext,hstop,hF,he⟩ := family sch.pos hgood
  have hp (i : Fin n) := (hnext i).corrected.1
  have hs := Finset.sum_nonneg (s := Finset.univ) fun i _ => (hp i).nonneg
  have hS := matrixCoordinateEnergy_projection_sum_sqrt_le U F hp
  have small (i : Fin n) (y q : CMatrix d) (hy : IsStarProjection y)
      (hpos : 0 < (normalizedTrace y).re)
      (hsmall : (normalizedTrace y).re ≤ 59/64 * (normalizedTrace (F i)).re)
      (hq : Wide.Candidate U k (Cover.state 0 F i) q) (hr : q.rank ≤ y.rank) : False := by
    have hc := ((hnext i).minimal q hq).trans hr
    have ht := matrixProjection_rank_trace_mono (hnext i).eligible.proj hy hc
    linarith only [ht,hsmall,hpos,(hnext i).mass.2]
  refine ⟨n,⟨k.B,F,k.pos,k.small,hp,hF,he,
    terminal_bound sch c k hs (by linarith only [hS,he]) hstop,?_⟩,?_,bounds sch.pos hnext⟩
  · intro i y hy hpos hsmall hby ho hE
    obtain ⟨q,hq,hr⟩ := Wide.candidate_of_test k hy hpos hby ho hE
    exact small i y q hy hpos hsmall hq hr
  · intro i y hy hpos hsmall hby ho hE
    obtain ⟨q,hq,hr⟩ := candidate_of_test k hy hpos hk hby ho hE
    exact small i y q hy hpos hsmall hq hr

end MIPStar.Connes.TracePot
