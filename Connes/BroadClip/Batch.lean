module

public import Connes.BroadClip.Matrix
public import Connes.BroadClip.Coverage
public import Connes.BroadClip.Energy

@[expose] public section
/-!
# Intermediate broad cuts

Each batch has a fixed family of test operators R. Its parameters
control operator sum, energy, half-coverage and leakage against R.
-/
namespace MIPStar.Connes.BroadClip
open ThomGame.Analysis Refine
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

def scale (r β : ℝ) := r*(16/5*β^2)
def price (r β e : ℝ) := Pulse.activeBudget e (scale r β) (r*β)
def spill (K A L : ℝ) := 5/4*L+10*K*A

variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d} {β A K r e C L : ℝ}
  {c : Channel U β} {R : Fin n → CMatrix d}

structure Batch (U : Fin h → UnitaryMatrix d) (R : Fin n → CMatrix d) (r e C L : ℝ) where
  P : Fin n → CMatrix d
  proj : ∀ i, IsStarProjection (P i)
  row : ∑ i, P i ≤ r • (1 : CMatrix d)
  energy : (∑ i, matrixCoordinateEnergy U (P i)) ≤ e
  coverage : deficit P ≤ C
  leakage : (∑ i, leak (R i) (P i)) ≤ L

def image (c : Channel U β) (B : Batch U R r e C L) (i : Fin n) := c.F (B.P i)

theorem row_image (c : Channel U β) {P : Fin n → CMatrix d}
    (hs : (∑ i, P i) ≤ r • (1:CMatrix d)) :
    ∑ i, c.F (P i) ≤ r • (1:CMatrix d) := by
  have ht := c.pos _ (sub_nonneg.mpr hs)
  rwa [map_sub,sub_nonneg,← Complex.coe_smul,map_smul,Complex.coe_smul,c.unital,map_sum] at ht

structure Guard (c : Channel U β) (R : Fin n → CMatrix d) (K A : ℝ) : Prop where
  profile : Pulse.Profile c
  pair : PairBound c K
  nonneg : 0 ≤ K
  pos : ∀ i, 0 ≤ R i
  total : (∑ i, matrixCoordinateEnergy U (R i)) ≤ A

theorem family_shift (b : Batch U R r e C L) (g : Guard c R K A) :
    (∑ i, leak (R i) (image c b i)) ≤ spill K A L := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    shift g.pair (g.pos i) (b.proj i).nonneg (b.proj i).le_one
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left b.leakage (by norm_num))
    (mul_le_mul_of_nonneg_left g.total (mul_nonneg (by norm_num) g.nonneg)))

theorem variance_price [NeZero d] [NeZero h] (f : Pulse.Profile c)
    {P : Fin n → CMatrix d} (hp : ∀ i, IsStarProjection (P i)) (hr : 0 < r)
    (hs : ∑ i, P i ≤ r • (1:CMatrix d)) (he : (∑ i, matrixCoordinateEnergy U (P i)) ≤ e) :
    (∑ i, matrixCoordinateEnergy U (c.F (P i))) ≤ scale r β ∧
      (∑ i, matrixCoordinateEnergy U (c.F (P i))) +
      (∑ i, Pulse.variance (c.F (P i))/2) ≤ price r β e := by
  have hG := Moment.effects c P (fun i => (hp i).nonneg) (fun i => (hp i).le_one) hr hs
  have ht := Pulse.estimate f P hp hr hs he
  refine ⟨hG,?_⟩
  unfold price scale Pulse.activeBudget
  unfold Pulse.activeBudget at ht
  linarith only [ht,hG]

theorem prices [NeZero d] [NeZero h] (b : Batch U R r e C L) (f : Pulse.Profile c) (hr : 0 < r) :
    (∑ i, matrixCoordinateEnergy U (image c b i)) ≤ scale r β ∧
      (∑ i, Pulse.variance (image c b i)/2) ≤ price r β e ∧ 0 ≤ price r β e := by
  obtain ⟨hG,ht⟩ := variance_price f b.proj hr b.row b.energy
  have h₀ := Finset.sum_nonneg (s:=Finset.univ)
    fun i _ => matrixCoordinateEnergy_nonneg U (c.F (b.P i))
  have h := (le_add_of_nonneg_left h₀).trans ht
  exact ⟨hG,h,(Finset.sum_nonneg fun i _ => div_nonneg
    (Pulse.variance_nonneg (c.pos _ (b.proj i).nonneg) (Pulse.map_le c (b.proj i).le_one))
    (by norm_num)).trans h⟩

end
end MIPStar.Connes.BroadClip
