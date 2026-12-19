import Connes.Phase3Small.Sector

namespace MIPStar.Connes.Phase3Small.Sector
open Square Matrix Finset AltPort
open Double (bitA bitB Test)
open Mux (Meter)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {w : Frame} {c : Test}
  (s : Packet w c T δ) (p : Peak s.rates)

theorem nonnegative (i j : J) : 0 ≤ s.rates i j :=
  mul_nonneg (by norm_num) (rectHSNorm_nonneg _ _)

theorem col_nonnegative (i : J) : 0 ≤ colCost s.rates i :=
  sum_nonneg fun _ _ => nonnegative s _ _

theorem bit_size (a : Meter Bool d) (b : Meter Bool k) (u : Bool) :
    size (a.P u*T-T*b.P u) = size (a.P true*T-T*b.P true) := by
  cases u
  · rw [show false = !true by rfl,Phase3Gap.complement a true,Phase3Gap.complement b true,
      Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,sub_sub_sub_cancel_left,
      size,size,rectHSNorm_sub_comm]
  · rfl

def gauge : Gauge s.square (A p) (B p) (C p) where
  ρ := s.rates
  a := div_nonneg (add_nonneg (sum_nonneg fun _ _ => col_nonnegative s _)
    (nonnegative s _ _)) (by norm_num)
  b := div_nonneg (nonnegative s _ _) (by norm_num)
  c := add_nonneg (col_nonnegative s _) (div_nonneg (sum_nonneg fun _ _ =>
    nonnegative s _ _) (by norm_num))
  mate i j := by
    apply from_pick
    rw [Square.Close,Packet.square,pick_obs,pick_obs,Packet.rates,
      mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact le_rfl
  shift j := by unfold A; linarith only [p.row j]
  keep j b := by
    rw [Square.Close,Packet.square,pick_obs,pick_obs,bit_size]
    unfold B
    have h := p.row j
    unfold Packet.rates bitA bitB at h ⊢
    linarith only [h]
  fix j := by unfold C; linarith only [p.col j]

theorem shift_le (e : energy s.rates ≤ 4*δ^2) : A p ≤ 7/2*δ := by
  unfold A
  linarith only [shift_cost s.pos e p.x]

#print axioms gauge
end
end MIPStar.Connes.Phase3Small.Sector
