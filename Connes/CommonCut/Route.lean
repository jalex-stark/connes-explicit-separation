module

public import Connes.CommonCut.Terminal
public import Connes.Wide.Path

@[expose] public section
/-! A completed trajectory from zero. Only its endpoint, scalar bounds
and lower-rank obstruction are retained. -/

namespace MIPStar.Connes.CommonCut

open ThomGame.Analysis
open Wide (outside family candidate_of_test)
open Permit (Quality)
open Refine (Channel)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d} {γ β ν η ρ : ℝ}

structure Route (_ : Schedule γ β ν η ρ) (U : Fin h → UnitaryMatrix d) (n : ℕ) where
  B : CMatrix d
  F : Fin n → CMatrix d
  base : 0 ≤ B
  small : (normalizedTrace B).re ≤ ρ
  proj : ∀ i, IsStarProjection (F i)
  mass : (∑ i, (normalizedTrace (F i)).re) ≤ 8/3
  energy : (∑ i, matrixCoordinateEnergy U (F i)) ≤ 3*η
  terminal : (normalizedTrace (matrixClosedLowSpectralCut (∑ i, F i) (1/1024))).re ≤ γ/4
  exclude : ∀ i : Fin n, ∀ y, IsStarProjection y → 0 < (normalizedTrace y).re →
    (normalizedTrace y).re ≤ 59/64 * (normalizedTrace (F i)).re →
    (normalizedTrace (B*y)).re ≤ (1/2:ℝ)^32 * (normalizedTrace y).re →
    (normalizedTrace (outside (Cover.state 0 F i)*y)).re ≤ 1/16 * (normalizedTrace y).re →
    matrixCoordinateEnergy U y ≤ (1/2:ℝ)^32 * (normalizedTrace y).re → False

variable [NeZero d] [NeZero h]

theorem select (c : Channel U β) (sch : Schedule γ β ν η ρ) (q : Quality U η ρ) : ∃ n, Nonempty (Route sch U n) := by
  obtain ⟨k,hgood⟩ := q
  obtain ⟨n,P,F,hnext,hstop,hF,he⟩ := family sch.pos hgood
  have hp (i : Fin n) := (hnext i).corrected.1
  have hs := Finset.sum_nonneg (s := Finset.univ) fun i _ => (hp i).nonneg
  have hS := matrixCoordinateEnergy_projection_sum_sqrt_le U F hp
  refine ⟨n,⟨⟨k.B,F,k.pos,k.small,hp,hF,he,
    terminal_bound sch c k hs (by linarith only [hS,he]) hstop,?_⟩⟩⟩
  intro i y hy hpos hsmall hby ho hE
  obtain ⟨q,hq,hqrank⟩ := candidate_of_test k hy hpos hby ho hE
  have hc := ((hnext i).minimal q hq).trans hqrank
  have ht := matrixProjection_rank_trace_mono (hnext i).eligible.proj hy hc
  linarith only [ht,hsmall,hpos,(hnext i).mass.2]

end MIPStar.Connes.CommonCut
