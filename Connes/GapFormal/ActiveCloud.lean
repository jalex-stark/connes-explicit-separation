import Connes.GapFormal.GateCloud

/-! Dinur/paper/costgrove.tex eq:largeractive. Different Young
weights on the constant part and on the centered part. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]

open Curve
variable [Field F] (c : Chart F)
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)

namespace Cloud
variable [DecidableEq ι] (d : Cloud F B ι) (u v : ι → ℂ)

omit [DecidableEq ι] in
/-- Use different quadratic bounds on the mean and centered inner products (eq:largeractive). -/
lemma split_inner (p : Draw A) (X Y : A → ι → ℂ) :
    2*p.E (fun a => ip (X a) (Y a)) ≤
      p.E (fun a => N₂ (X a)) + N₂ (p.mean Y) + var p X + var p Y/2 := by
  have h := p.jensen (fun a => X a - (1/2:ℝ) • Y a)
  have c : p.mean (fun a => (1/2:ℝ) • Y a) = (1/2:ℝ) • p.mean Y := by
    simp only [Draw.mean,Finset.smul_sum]
    exact sum_congr rfl fun a _ => smul_comm _ _ _
  rw [mean_diff,c] at h
  simp only [sq_sub,sq_scale,ip_smul_r,Draw.sub,Draw.add,Draw.scale] at h
  unfold var
  linarith only [h,sq_nonnegative (p.mean X - p.mean Y) |>.trans_eq (sq_sub _ _)]

omit [DecidableEq ι] in
/-- Subtracting a random vector from a constant preserves variance (eq:largeractive). -/
lemma var_sub (p : Draw A) (X : A → ι → ℂ) (x : ι → ℂ) :
    var p (fun a => x-X a) = var p X := by
  simp only [var,mean_diff,mean_const,sq_sub,Draw.sub,Draw.add,Draw.const,
    Draw.scale,← Draw.mean_ip]
  ring

/-- Difference from the mean tested vector on each line (eq:largeractive). -/
def residual (w : Line F) := v - d.meanHit u w
/-- Squared distance from the overall tested mean (eq:largeractive). -/
def drift := N₂ (v-d.overall u)

/-- Bound the residual inner product using drift and both line variances (eq:largeractive). -/
lemma weighted_inner :
    2*(Lns).E (fun w => ip (d.residual v v w) (d.residual u v w)) ≤
    d.cost v + d.drift u v + d.variation v + d.variation u/2 := by
  have g := split_inner (Lns) (d.residual v v) (d.residual u v)
  unfold residual at g
  simp only [var_sub,mean_diff,mean_const] at g
  refine g.trans (add_le_add (add_le_add (add_le_add ?_ le_rfl) le_rfl) le_rfl)
  refine Draw.mono _ fun w => ?_
  have t := Leakage.effect v (d.gate w).J_pos (d.gate w).J_le
  rw [Gate.J,sub_mulVec,one_mulVec] at t
  rw [Gate.bad,Gate.J,sub_mulVec,one_mulVec]
  exact t

/-- Bound active cost by drift, line variances and the cutoff correction (eq:largeractive). -/
theorem active :
    d.cost v ≤ d.drift u v + d.variation v + d.variation u/2 +
      2*h*√(d.cost v)*√(d.cost u) := by
  have e := (Lns).mono fun w => (d.gate w).active u v
  have a := (Lns).cs (fun w => (d.gate w).bad_nn v) (fun w => (d.gate w).bad_nn u)
    (fun _ => le_rfl)
  have k := mul_le_mul_of_nonneg_left a h_pos.le
  have b := d.weighted_inner u v
  simp only [mul_assoc,Draw.add,Draw.scale,Gate.J,sub_mulVec,one_mulVec] at e
  unfold residual meanHit at b
  unfold cost at b ⊢
  linarith only [e,k,b]

end Cloud
#print axioms Cloud.weighted_inner
#print axioms Cloud.active
end Grove
end MIPStar.GapFormal.ScalePrice
