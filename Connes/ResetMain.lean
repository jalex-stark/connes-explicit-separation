module

public import Connes.ResetPair
public import Connes.ResetBlocks

@[expose] public section
/-! RESET §7. A finite tuple for the modified Markov operator. It
reduces the original partition exactly. -/
namespace MIPStar.Connes.Reset

open ThomGame.Analysis Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {m n : ℕ} {E D : Fin n → CMatrix m}

theorem scalar_cost {a b t : ℝ} (p : 0 < a) (t₀ : 0 ≤ t) (h : b ≤ a*(8*t)) :
    (4*(a*2))⁻¹ * b ≤ 4*t := by
  rw [inv_mul_le_iff₀ (by positivity)]
  linarith only [h,mul_nonneg p.le t₀]

theorem scalar_control {a b x t : ℝ} (p : 0 < a) (u : 0 ≤ b) (h : a*t ≤ 2*x)
    (g : x ≤ 2*b) : t ≤ 64*((4*(a*2))⁻¹ * b) := by
  rw [← mul_assoc,← div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [h,g,u]

namespace System
variable (S : System E D)

abbrev sample := S.Ω × Bool

def turn (z : S.sample) := pairOf (S.op z.1) (S.norm z.1) z.2

def tuple (i : Fin (Fintype.card S.sample)) := S.turn ((Fintype.equivFin S.sample).symm i)

def price (s : S.Ω) (X : CMatrix m) :=
  ∑ b, hsNorm (br (pairOf (S.op s) (S.norm s) b).val X)^2

theorem energy (X : CMatrix m) : matrixCoordinateEnergy S.tuple X =
    (4 * ((Fintype.card S.Ω:ℝ)*2))⁻¹ * ∑ s, S.price s X := by
  have e : (∑ i, hsNorm (br (S.tuple i).val X)^2) =
      ∑ z : S.sample, hsNorm (br (S.turn z).val X)^2 :=
    Fintype.sum_equiv (Fintype.equivFin S.sample).symm _ _ (fun _ => rfl)
  change (4 * (Fintype.card S.sample:ℝ))⁻¹ * (∑ i, hsNorm (br (S.tuple i).val X)^2) = _
  rw [e,Fintype.sum_prod_type]
  congr 2
  simp [sample]

theorem verified [NeZero m] : Remedy.Reset E D S.tuple := by
  constructor
  · intro i j
    exact pair_comm (S.norm _) (S.proj i) (S.commute _ i) _
  · intro X hx
    rw [S.energy]
    have p (s : S.Ω) : S.price s X ≤ 8 * ∑ i, (normalizedTrace (D i)).re :=
      (pair_cost (S.norm s) hx).trans_eq (by rw [S.cost])
    have k : (0:ℝ) ≤ ∑ i, (normalizedTrace (D i)).re := by
      obtain ⟨s⟩ := (inferInstance : Nonempty S.Ω)
      rw [← S.cost s]
      exact sq_nonneg _
    apply scalar_cost (Nat.cast_pos.mpr Fintype.card_pos) k
    simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s := univ) (fun s _ => p s)
  · intro i X x u r
    rw [S.energy]
    apply scalar_control (Nat.cast_pos.mpr Fintype.card_pos) _ (S.detect i X x u r)
    · rw [Finset.mul_sum]
      exact sum_le_sum fun s _ => pair_lower (S.norm s) X
    · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

end System

theorem exists_reset [NeZero m] (E D : Fin n → CMatrix m) (hp : ∀ i, IsStarProjection (E i))
    (ho : Pairwise (fun i j => E i * E j = 0)) (ht : ∑ i, E i = 1)
    (hd : ∀ i, 0 ≤ D i) (hl : ∀ i, D i ≤ E i) :
    ∃ l, NeZero l ∧ ∃ R : Fin l → UnitaryMatrix m, Remedy.Reset E D R := by
  let S : System E D := ⟨hp,ho,ht,hd,hl,fun i => pool (hp i)⟩
  exact ⟨Fintype.card S.sample,⟨Fintype.card_pos.ne'⟩,S.tuple,S.verified⟩

#print axioms exists_reset
end
end MIPStar.Connes.Reset
