import Connes.Phase3Small.BeamDeliver

/-! Keep individual first-row prices through the first square. The
Fourier expansion of one shift uses the specified column twice. -/
namespace MIPStar.Connes.Phase3Wing.Lantern
open Square Matrix AltPort Finset Phase3Small
open Win (sign colsign)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε A B C : ℝ} {g : Snap T ε}
    (r : Gauge g A B C) (p : Sector.Peak r.ρ)

def center := massCost r.ρ / 2
def top := rowCost r.ρ / 2
def tip (j : J) := r.ρ 0 j / 2
def lane (j : J) := center r + tip r j
def aliceFee := (1733/1000)*center r + (1/2)*top r + (1/4)*tip r p.x

theorem pos (i j : J) : 0 ≤ r.ρ i j :=
  (rectHSNorm_nonneg _ _).trans (r.mate i j)

theorem tip_pos (j : J) : 0 ≤ tip r j := div_nonneg (pos _ _ _) (by norm_num)
theorem center_pos : 0 ≤ center r :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => pos _ _ _) (by norm_num)
theorem lane_pos (j : J) : 0 ≤ lane r j := add_nonneg (center_pos _) (tip_pos _ _)
theorem top_pos : 0 ≤ top r := div_nonneg (sum_nonneg fun _ _ => pos _ _ _) (by norm_num)
theorem fee_pos : 0 ≤ aliceFee r p := by
  unfold aliceFee
  have := center_pos r
  have := top_pos r
  have := tip_pos r p.x
  positivity

theorem tip_sum : top r = ∑ j, tip r j := by
  simp only [top,rowCost,tip,Finset.sum_div]

theorem cost_sum : top r ≤ center r := by
  apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 2)
  exact sum_le_sum fun j _ =>
    single_le_sum (f:=fun i => r.ρ i j) (fun i _ => pos _ _ _) (mem_univ _)

theorem tip_peak (j : J) : tip r j ≤ tip r p.x :=
  div_le_div_of_nonneg_right (p.row _) (by norm_num)

theorem tip_total : tip r p.x ≤ top r := by
  rw [tip_sum]
  exact single_le_sum (f:=tip r) (fun i _ => tip_pos r i) (mem_univ _)

theorem top_le : top r ≤ 3*tip r p.x := by
  rw [tip_sum,Fin.sum_univ_three]
  linarith only [tip_peak r p 0,tip_peak r p 1,tip_peak r p 2]

theorem fee_bound {m t b : ℝ} (ht : t ≤ m) (hb : b ≤ t) (hp : t ≤ 3*b) :
    3*m^2+2*m*t+t*b ≤ ((1733/1000)*m + (1/2)*t + (1/4)*b)^2 := by
  have x := sub_nonneg.mpr ht
  have y := sub_nonneg.mpr hb
  have z := sub_nonneg.mpr hp
  linarith only [sq_nonneg (m-t),sq_nonneg (t-b),sq_nonneg (3*b-t),
    mul_nonneg x y,mul_nonneg x z,mul_nonneg y z]

theorem fee_sq : lane r 0 ^ 2 + lane r 1 ^ 2 + lane r 2 ^ 2 ≤ aliceFee r p ^ 2 := by
  apply le_trans _ (fee_bound (cost_sum r) (tip_total r p) (top_le r p))
  rw [tip_sum,Fin.sum_univ_three]
  unfold lane
  have h (j : J) := mul_le_mul_of_nonneg_left (tip_peak r p j) (tip_pos r j)
  linarith only [h 0,h 1,h 2]

theorem relay (i : J) (hi : i ≠ 0) (j : J) (a : I) :
    Step (lane r j) (g.atC a) (g.atC (plus (move j) a)) (g.u i j) (g.v i j) := by
  apply close_four
  rw [Snap.atC,Snap.atC,L,R,Matrix.mul_assoc _ T,← Matrix.mul_smul,Obs.expand_apply,Obs.expand_apply]
  rw [Matrix.mul_add,Matrix.mul_sum,Fin.sum_univ_three,Fin.sum_univ_three]
  simp only [Matrix.mul_smul]
  have h := Square.Close.add (r.mate i j) (((r.term i hi j a 0).add
    (r.term i hi j a 1)).add (r.term i hi j a 2))
  exact h.mono (by rw [r.charges]; unfold lane center tip; linarith)

def Fine : Prop :=
  ∀ j s, Square.Close (tip r j) ((g.p 0).pick (fun i => decide (sign i j = s))*T)
    (T*(g.q j).pick (fun i => decide (colsign i j 0 = s)))

theorem fine {w : Frame} {c : Double.Test} (s : Packet w c T ε) (q : Sector.Peak s.rates) :
    Fine (Beam.gauge s q) := by
  intro j b
  simp only [Beam.square,Beam.key_a,Beam.key_b,Square.Close,Packet.square,pick_obs,pick_obs,
    Sector.bit_size]
  change _ ≤ s.rates 0 j/2
  rw [Packet.rates,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact le_rfl

#print axioms fee_sq
#print axioms relay
#print axioms fine
end
end MIPStar.Connes.Phase3Wing.Lantern
