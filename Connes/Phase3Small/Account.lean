import Connes.Phase3Small.Energy
import Connes.Phase3Small.Capture

/-! Joint accounting before the first lift. Each sign is charged only
its own disagreement amplitude. Their squared charges sum to at most
four times the total unweighted miss probability. -/
namespace MIPStar.Connes.Phase3Small
open Square Matrix Finset AltPort Crown
open Double (Test bitA bitB Readout)
open Frame (played)
open Mux (Meter coarse_sq)
open Nine (twice)
open Win (sign colsign)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {w : Frame} {c : Test} {δ ε : ℝ}

theorem from_pick (g : Snap T ε) (i j : J)
    (h : Square.Close (δ/2) ((g.p i).pick (fun a => decide (sign a j = true)) * T)
      (T*(g.q j).pick (fun a => decide (colsign a j i = true)))) :
    Step δ T T (g.u i j) (g.v i j) := by
  rw [Step,L,R,Snap.u,Snap.v,Obs.row,Obs.col,Snap.signed,Snap.signed,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.one_mul,Matrix.mul_one,Matrix.smul_mul,Matrix.mul_smul,Square.Close,sub_sub_sub_cancel_left,
    ← smul_sub,size,rectHSNorm_smul,Complex.norm_ofNat,rectHSNorm_sub_comm]
  unfold Square.Close size at h
  linarith

namespace Packet
variable (s : Packet w c T δ)

def rates (i j : J) := 2*size ((((s.p i).post Prod.fst).post (bitA j)).P true*T -
  T*(((s.q j).post Prod.fst).post (bitB j i)).P true)

def gauge (h : energy s.rates ≤ 4*δ^2) : Gauge s.square (7/2*δ) δ (21/4*δ) where
  ρ := s.rates
  a := mul_nonneg (by norm_num) s.pos
  b := s.pos
  c := mul_nonneg (by norm_num) s.pos
  mate i j := by
    apply from_pick
    rw [Square.Close,square,pick_obs,pick_obs,rates,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact le_rfl
  shift j := by linarith only [shift_cost s.pos h j]
  keep j b := by
    rw [square,pick_obs,pick_obs]
    exact s.sync 0 j b
  fix j := by linarith only [col_cost s.pos h j,row_cost s.pos h]

#print axioms gauge
end Packet

namespace Account
variable {l t : ℕ} {f : Readout l} {g : Readout t}
  {P : J → Meter (Fin l) d} {Q : J → Meter (Fin t) k}
  {corr : Corr J J (Fin l) (Fin t)}

theorem whole (hc : corr.IsProb) (hs : 9*(1 - (played w c f g).winProb corr) ≤ δ^2) :
    (∑ i, ∑ j, missProb (played w c f g) corr i j) ≤ δ^2 := by
  have hp : (played w c f g).total ≠ 0 := by rw [Frame.total]; norm_num
  have v := all_misses hp hc
  have he : ∀ i j, (played w c f g).w i j = 1 := fun _ _ => rfl
  simp only [Game.μ,Frame.total,he,← Finset.mul_sum] at v
  linarith only [v,hs]

theorem limit (hc : corr.IsProb) (hs : 9*(1 - (played w c f g).winProb corr) ≤ δ^2)
    (x j : J) : missProb (played w c f g) corr x j ≤ δ^2 :=
  (at_le (fun i j => miss_nonneg (G:=played w c f g) hc i j) x j).trans (whole hc hs)

theorem capture (hd : 0 ≤ δ) (hc : corr.IsProb) (hs : 9*(1 - (played w c f g).winProb corr) ≤ δ^2)
    (hr : ∀ x y u v, size ((P x).P u*T*(Q y).P v)^2 = corr x y u v) :
    ∃ s : Packet w c T δ, energy s.rates ≤ 4*δ^2 := by
  refine ⟨⟨⟨fun x => (P x).post (f x),fun j => (Q j).post (g j),hd,?_⟩,?_⟩,?_⟩
  · intro A B _ _ _ _ x j F G u v h
    apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) hd).mp
    rw [twice,twice,coarse_sq]
    apply le_trans _ (limit hc hs x j)
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    rw [hr]
    split
    · rename_i t
      have e : (played w c f g).V x j a b = false := h _ _ t.1 t.2
      rw [e,if_neg (by decide)]
    · exact ite_nonneg le_rfl (hc.nonneg _ _ _ _)
  · intro i j b
    simp only [twice]
    apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) hd).mp
    apply le_trans _ (limit hc hs i j)
    refine Phase3Gap.parity_le _ _ _ _ _ b (hr i j) ?_
    intro a b hv
    exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hv).1

  rw [energy,sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (whole hc hs) (show (0:ℝ) ≤ 4 by norm_num))
  simp only [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  simp only [Packet.rates,twice,mul_pow]
  rw [show (2:ℝ)^2 = 4 by norm_num]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine Phase3Gap.parity_le _ _ _ _ _ true (hr i j) ?_
  intro a b hv
  exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hv).1

#print axioms whole
#print axioms capture
end Account
end
end MIPStar.Connes.Phase3Small
