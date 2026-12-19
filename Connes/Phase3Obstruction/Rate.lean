import Connes.Phase3Obstruction.Arcs
import Connes.Phase3Obstruction.Cost

/-! Evaluate the three kinds of charge on a transported weight.
Average the cost over the central digit before averaging over the power.
The negative shift is a permutation of the positive one. -/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Crown.Grid FiveSharp Weighted Hinge Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 580000
set_option maxRecDepth 12000
noncomputable section
variable {d : ℕ} {D X : CMatrix d} {ε L : ℝ} {B : Base d}

def Rate (D X : CMatrix d) (L : ℝ) : Prop :=
  ∀ {u v : UnitaryMatrix d} {e : ℝ}, WeightedNear D e u v → price u v X ≤ 2*e^2 + 8*L

theorem standardRate {T : Chan d} (h : Mixed T) (hd : IsSelfAdjoint D)
    (hl : pot D (T D) ≤ L) : Rate D (T (D^2)) L := by
  intro x y e w
  apply (h.price_le hd _ _).trans
  rw [price_sq _ _ hd]
  linarith only [hl,pow_le_pow_left₀ (hsNorm_nonneg _) w 2]

theorem laneRate (u : Raw B D ε) (h : Rate D X L) (a b : Fin 5) (i j k n : F) :
    lane B a b i j k n X ≤
      (2*ε^2)*((sectionCost n j k)^2+(sectionCost n j (k+n*j))^2+2*arcY n^2)+32*L := by
  obtain ⟨p,q,r,t⟩ := arcBounds (u.section_data a b) n i j k
  have w : lane B a b i j k n X ≤ 2*(sectionCost n j k*ε)^2 + 8*L +
      (2*(arcY n*ε)^2 + 8*L + (2*(sectionCost n j (k+n*j)*ε)^2 + 8*L +
      (2*(arcY n*ε)^2 + 8*L))) := by
    rw [lane,LinearMap.sum_apply]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty,sum_empty,add_zero]
    exact add_le_add (h p) (add_le_add (h q) (add_le_add (h r) (h t)))
  exact w.trans_eq (by ring)

theorem digitRate (u : Raw B D ε) (h : Rate D X L) (a b : Fin 5) (i j n : F) :
    avg (fun k => lane B a b i j k n X) ≤
      (4*ε^2)*((arcX n ^ 2 + 289080^2) + arcY n ^ 2)+32*L := by
  have t := avg_mono (fun k => laneRate u h a b i j k n)
  have e : avg (fun k => sectionCost n j (k+n*j)^2) = avg (fun k => sectionCost n j k^2) :=
    avg_equiv (Equiv.addRight (n*j)) (fun k => sectionCost n j k^2)
  rw [avg_add,avg_mul,avg_const,avg_add,avg_const,avg_add,e] at t
  linarith only [t,mul_le_mul_of_nonneg_right (costMean n j) (sq_nonneg ε)]

theorem panelRate (u : Raw B D ε) (h : Rate D X L) (a b : Fin 5) :
    panel B a b X ≤ 4*ε^2*524000000000+32*L := by
  rw [eval_panel]
  apply avg_le
  intro i
  apply avg_le
  intro j
  rw [avg_comm]
  apply (avg_mono (digitRate u h a b i j)).trans
  rw [avg_add,avg_mul,avg_const]
  exact add_le_add (mul_le_mul_of_nonneg_left arcMean (by positivity)) le_rfl

def lampRate (ε L : ℝ) := 35/512 * (4*ε^2*524000000000+32*L)
def shearRate (ε L : ℝ) := 1/2 * (2*(207000*ε)^2+8*L)
def tipRate (ε L : ℝ) := 84/64 * (2*(1524000*ε)^2+8*L)

theorem lampBound (u : Raw B D ε) (h : Rate D X L) : lampPrice B X ≤ lampRate ε L := by
  have m := panelRate u h
  rw [lampRate,lampEval,off,diag]
  linarith only [m 0 0,m 1 1,m 2 2,m 3 3,m 4 4,m 0 1,m 0 2,m 0 3,m 0 4,
    m 1 2,m 1 3,m 1 4,m 2 3,m 2 4,m 3 4]

theorem shearBound (u : Raw B D ε) (h : Rate D X L) : shearPrice B X ≤ shearRate ε L :=
  mul_le_mul_of_nonneg_left (toll_le B.shears (fun p => h (endpointsTight u p)))
    (by norm_num : (0:ℝ) ≤ 1/2)

theorem tipBound (u : Raw B D ε) (h : Rate D X L) : 1/64 * extras B X ≤ tipRate ε L := by
  have m := extras_le B (X:=X) (b:=2*(1524000*ε)^2+8*L)
    (fun j => h (tested_iff.mp (Carry.tested u) (.inr (.inr j))))
  unfold tipRate
  linarith only [m]

#print axioms lampBound
#print axioms shearBound
#print axioms tipBound
end
end MIPStar.Connes.Phase3Obstruction
