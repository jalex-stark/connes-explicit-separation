import Connes.JointTest.Select
import Deprecated.Connes.CommonCut.Excess
import Deprecated.Connes.FaceTest.Distance
import Deprecated.Connes.CommonCut.Reserve
import Deprecated.Connes.Refine.Reconstruct
import Deprecated.Connes.TallGap.Amount
import Deprecated.Connes.ThermalReady
import Deprecated.Connes.TightCharge.Allowance
import Deprecated.Connes.HalfStack.Dimension
import Deprecated.Connes.ResetMain

/-! Declarations formerly in `Connes.JointTest.Select` that no main theorem uses. -/

/-! Retain both exclusions for the same minimal projections. -/
namespace MIPStar.Connes.JointTest

open AltPort
open Wide (outside family)
open CommonCut (Schedule Route terminal_bound)
open Refine (Channel)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d} {γ β ν η ρ : ℝ}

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
