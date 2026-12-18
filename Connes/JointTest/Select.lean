module

public import Connes.JointTest.Candidate
public import Connes.CommonCut.Excess
public import Connes.FaceTest.Distance
public import Connes.CommonCut.Reserve
public import Connes.TallGap.Stacked
public import Connes.Pulse.Pair

@[expose] public section
/-! Retain both exclusions for the same minimal projections. -/
namespace MIPStar.Connes.JointTest

open ThomGame.Analysis
open Wide (outside family)
open CommonCut (Schedule Route terminal_bound)
open Refine (Channel)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d} {γ β ν η ρ : ℝ}

def Joint {sch : Schedule γ β ν η ρ} (a : Route sch U n) : Prop :=
  ∀ i : Fin n, ∀ y, IsStarProjection y → 0 < (normalizedTrace y).re →
    (normalizedTrace y).re ≤ 59/64 * (normalizedTrace (a.F i)).re →
    (normalizedTrace (a.B*y)).re ≤ (1/2:ℝ)^32 * (normalizedTrace y).re →
    (normalizedTrace (outside (Cover.state 0 a.F i)*y)).re ≤ 1/16 * (normalizedTrace y).re →
    matrixCoordinateEnergy U y / 4 + (normalizedTrace (a.B*y)).re ≤
      (1/2:ℝ)^32 * (normalizedTrace y).re → False

theorem select [NeZero d] [NeZero h] (c : Channel U β) (sch : Schedule γ β ν η ρ)
    (q : Approved U η ρ) : ∃ n, ∃ a : Route sch U n, Joint a := by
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
    terminal_bound sch c k hs (by linarith only [hS,he]) hstop,?_⟩,?_⟩
  · intro i y hy hpos hsmall hby ho hE
    obtain ⟨q,hq,hr⟩ := Wide.candidate_of_test k hy hpos hby ho hE
    exact small i y q hy hpos hsmall hq hr
  · intro i y hy hpos hsmall hby ho hE
    obtain ⟨q,hq,hr⟩ := candidate_of_test k hy hpos hk hby ho hE
    exact small i y q hy hpos hsmall hq hr

end MIPStar.Connes.JointTest
