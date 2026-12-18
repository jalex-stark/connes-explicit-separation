module

public import Connes.Wide.Candidate
public import Connes.SmoothCover.Family
public import Connes.Cover.Coverage
public import Connes.GyzInterface

@[expose] public section
/-! Use the finite-potential trajectory and telescoping of Gao–Yu–Zhi
(MatrixALTSelectionTermination and MatrixALTSelectionFamily), now
starting at zero and with the trace-tested candidates from Candidate. -/

namespace MIPStar.Connes.Wide

open ThomGame.Analysis
open Permit (Allowance)
open Refine (Channel)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ} [NeZero d] {U : Fin h → UnitaryMatrix d}
variable {η ρ : ℝ} {k : Allowance d ρ}

theorem path
    (good : ∀ p : CMatrix d, IsStarProjection p → p ≠ 0 → p ≤ k.R → k.credit p →
      matrixCoordinateEnergy U p ≤ Cover.kappa * (normalizedTrace p).re / 64 →
      ∃ F, MatrixProjectionImprovement U Cover.kappa η p F) :
    ∃ n, ∃ S : ℕ → CMatrix d, S 0 = 0 ∧ (∀ i, 0 ≤ S i) ∧
      (¬∃ p, Candidate U k (S n) p) ∧
      ∀ i < n, ∃ p F, Next η U k (S i) p F ∧ S (i+1) = S i + F := by
  let X := {S : CMatrix d // 0 ≤ S}
  let φ : X → ℝ := fun S => matrixALTSelectionPotential S.val
  let terminal : X → Prop := fun S => ¬∃ p, Candidate U k S.val p
  let step : X → X → Prop := fun S T => ∃ p F, Next η U k S.val p F ∧ T.val = S.val + F
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hδ : 0 < 1 / (8 * (d : ℝ)) := by positivity
  have hupper : ∀ S : X, φ S ≤ 1 := fun S => matrixALTSelectionPotential_le_one S.prop
  have hnext : ∀ S : X, ¬terminal S → ∃ T : X,
      step S T ∧ φ S + 1 / (8 * (d : ℝ)) ≤ φ T := by
    intro S hn
    obtain ⟨p,F,a⟩ := choose_next good (S := S.val) (Classical.not_not.mp hn)
    refine ⟨⟨_,add_nonneg S.prop a.corrected.1.nonneg⟩,⟨p,F,a,rfl⟩,?_⟩
    have ht := matrixTraceReal_nonzero_projection_ge_inv a.eligible.proj a.eligible.nonzero
    unfold matrixTraceReal at ht
    rw [←normalizedTrace_re] at ht
    change matrixALTSelectionPotential S.val + _ ≤ matrixALTSelectionPotential (S.val + F)
    rw [show 1 / (8 * (d : ℝ)) = (1/8 : ℝ) * (d:ℝ)⁻¹ by ring]
    linarith only [ht,inv_pos.mpr hd,a.mass.1,a.increment S.prop]
  let start : X := ⟨0,le_rfl⟩
  have hbudget : 1 - ((8 * d : ℕ) : ℝ) * (1 / (8 * (d : ℝ))) ≤ φ start := by
    have he : 1 - ((8 * d : ℕ) : ℝ) * (1 / (8 * (d : ℝ))) = 0 := by
      push_cast
      field_simp
      norm_num
    rw [he]
    exact matrixALTSelectionPotential_nonneg start.prop
  obtain ⟨n, _, S, hstart, hterm, hpath⟩ :=
    exists_finite_terminal_path φ terminal step hδ hupper hnext (8 * d) start hbudget
  exact ⟨n, fun i => (S i).val, congrArg Subtype.val hstart, fun i => (S i).prop, hterm,hpath⟩

theorem family (hpη : 0 < η)
    (good : ∀ p : CMatrix d, IsStarProjection p → p ≠ 0 → p ≤ k.R → k.credit p →
      matrixCoordinateEnergy U p ≤ Cover.kappa * (normalizedTrace p).re / 64 →
      ∃ F, MatrixProjectionImprovement U Cover.kappa η p F) :
    ∃ n, ∃ P F : Fin n → CMatrix d, (∀ i : Fin n, Next η U k (Cover.state 0 F i) (P i) (F i)) ∧
      (¬∃ p, Candidate U k (∑ i, F i) p) ∧
      (∑ i, (normalizedTrace (F i)).re) ≤ 8/3 ∧
      (∑ i, matrixCoordinateEnergy U (F i)) ≤ 3*η := by
  obtain ⟨n,S,h₀,hs,ht,hpath⟩ := path good
  choose P F h hnext using fun i : Fin n => hpath i i.isLt
  have hS (i : ℕ) (hi : i ≤ n) : S i = Cover.state 0 F i :=
    matrixFiniteTrajectory_partialSum S F h₀ hnext i hi
  rw [hS n le_rfl,Cover.state,matrixExtendFiniteFamily_total,zero_add] at ht
  have hi (i : Fin n) : 3/8 * (normalizedTrace (F i)).re ≤
      matrixALTSelectionPotential (S (i.val+1)) - matrixALTSelectionPotential (S i) := by
    rw [hnext i]
    exact (h i).increment (hs _)
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
  rw [←Finset.mul_sum,Fin.sum_univ_eq_sum_range (fun k =>
    matrixALTSelectionPotential (S (k+1)) - matrixALTSelectionPotential (S k)),
      Finset.sum_range_sub (fun k => matrixALTSelectionPotential (S k))] at he
  have hm : (∑ i, (normalizedTrace (F i)).re) ≤ 8/3 := by
    linarith only [he,matrixALTSelectionPotential_le_one (hs n),
      matrixALTSelectionPotential_nonneg (hs 0)]
  have hp := Finset.sum_le_sum (s := Finset.univ) fun i _ => (h i).mass.1
  rw [←Finset.mul_sum] at hp
  have hq : (∑ i, (normalizedTrace (P i)).re) ≤ 3 := by linarith only [hm,hp]
  have hu := Finset.sum_le_sum (s := Finset.univ) fun i _ => (h i).corrected.2.2.2.2
  rw [←Finset.mul_sum] at hu
  refine ⟨n,P,F,?_,ht,hm,hu.trans ?_⟩
  · intro i
    rw [←hS _ i.isLt.le]
    exact h i
  · rw [mul_comm 3 η]
    exact mul_le_mul_of_nonneg_left hq hpη.le

end MIPStar.Connes.Wide
