import Connes.Phase3Obstruction.Pump
import Connes.Phase3Obstruction.Rate
import Connes.Phase3Obstruction.ChainTight

/-!
Charge the five local order tests also at the four translated starts.
This makes the shorter orbit estimate available at the weighted points
that matter for the movement and mixed estimates.
-/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Weighted Hinge Heat Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 540000
set_option maxRecDepth 12000
noncomputable section
variable {d n k : ℕ} {B : Base d} {D X : CMatrix d} {q θ : ℝ}

def view (B : Base d) (i : Option (Fin 4)) : UnitaryMatrix d :=
  i.elim 1 (out B)

def spot (B : Base d) (j : Option (Fin 4)) (i : Fin 5) : Charge d :=
  price ((B.H i)^19 * view B j) (view B j)

theorem spotApply (B : Base d) (j : Option (Fin 4)) (i : Fin 5) (X : CMatrix d) :
    spot B j i X = price ((B.H i)^19) 1 (act (view B j) X) := by
  rw [price_act,one_mul]
  rfl

def Orders (B : Base d) (q : ℝ) (X : CMatrix d) : Prop :=
  ∀ j i, spot B j i X ≤ q^2

theorem Orders.powers (h : Orders B q X) (hp : 0 ≤ X) (hu : X ≤ 1) (j : Option (Fin 4)) :
    let Y := act (view B j) X
    cost B.powers Y ≤ 96/100*totalFive B.H Y + 22000*q^2 := by
  let Y := act (view B j) X
  have p := (sound_act (view B j)).pos hp
  have u := (sound_act (view B j)).le_one hu
  have v (i : Fin 5) : disp (B.H i ^ 19) Y ^ 2 ≤ 4*q^2 := by
    have a := h j i
    rw [spotApply] at a
    have b := (sq_le_price _ _ p u).trans a
    have l := weighted_conjugate (B.H i ^ 19) 1 p.isSelfAdjoint
    have eq : act (1:UnitaryMatrix d) Y = Y := by
      change (1:CMatrix d)*Y*star (1:CMatrix d) = Y
      simp
    change hsNorm (act (B.H i ^ 19) Y - act 1 Y) ≤ _ at l
    rw [eq] at l
    change disp (B.H i ^ 19) Y ≤ _ at l
    linarith only [b,pow_le_pow_left₀ (disp_pos _ _) l 2]
  have z (i : Fin 5) : (∑ t : Crown.Grid.F, disp (B.H i ^ t.val) Y^2) ≤
      364 * disp (B.H i) Y^2 + 1600000 * q^2 := by
    linarith only [tightOrbit (B.H i) Y,v i]
  have t := sum_le_sum (s:=univ) (fun i _ => z i)
  rw [← B.sum_pow (fun z => disp z Y ^ 2),sum_add_distrib,← mul_sum,cost_sum,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,Nat.cast_ofNat] at t
  change cost B.powers Y ≤ 96/100*totalFive B.H Y + _
  unfold totalFive
  linarith only [t,show 0 ≤ ∑ i, disp (B.H i) Y ^ 2 from sum_nonneg fun _ _ => sq_nonneg _,
    sq_nonneg q]

variable [NeZero d]

omit [NeZero d] in
theorem spotPos (B : Base d) (hp : 0 ≤ X) (j i) : 0 ≤ spot B j i X :=
  price_nonneg _ _ hp

#print axioms Orders.powers
end
end MIPStar.Connes.Phase3Obstruction
