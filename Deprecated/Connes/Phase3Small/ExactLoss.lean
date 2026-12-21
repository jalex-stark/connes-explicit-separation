import Deprecated.Connes.Phase3Small.Capture

/-! There are exactly nine question pairs. Use the square root of nine
in the amplitude bound before rounding the final exponent. -/
namespace MIPStar.Connes.Phase3Small.Sharp
open Square AltPort Crown Finset
open Double (Readout Test)
open Frame (played)
open Mux (Meter coarse_sq)
open Nine (twice)
noncomputable section
variable {d k r l t : ℕ} {T : Rect d k} {w : Frame} {c : Test}
  {f : Readout l} {g : Readout t} {P : J → Meter (Fin l) d} {Q : J → Meter (Fin t) k}
  {corr : Corr J J (Fin l) (Fin t)}

def err (r : ℕ) := (3/2)*tiny r

theorem err_nonneg (r : ℕ) : 0 ≤ err r := mul_nonneg (by norm_num) (tiny_pos _).le

theorem limit (hc : corr.IsProb) (hs : 1 - (played w c f g).winProb corr ≤ tiny (r*2+2))
    (x j : J) : missProb (played w c f g) corr x j ≤ (err r)^2 := by
  have hp : 0 < (played w c f g).total := by rw [Frame.total]; norm_num
  have h := at_le (fun i j => mul_nonneg ((played w c f g).μ_nonneg i j)
    (miss_nonneg (G:=played w c f g) hc i j)) x j
  rw [all_misses hp.ne' hc,Game.μ,show (played w c f g).w x j = 1 from rfl,
    div_mul_eq_mul_div,one_mul,div_le_iff₀ hp] at h
  apply h.trans
  rw [Frame.total]
  apply (mul_le_mul_of_nonneg_right hs (by norm_num : (0:ℝ) ≤ 9)).trans
  unfold tiny err
  rw [tiny,pow_add,pow_mul]
  exact le_of_eq (by ring)

theorem capture (hc : corr.IsProb) (hs : 1 - (played w c f g).winProb corr ≤ tiny (r*2+2))
    (hr : ∀ x y u v, size ((P x).P u*T*(Q y).P v)^2 = corr x y u v) :
    Nonempty (Packet w c T (err r)) := by
  refine ⟨⟨⟨fun x => (P x).post (f x),fun j => (Q j).post (g j),err_nonneg _,?_⟩,?_⟩⟩
  · intro A B _ _ _ _ x j F G u v h
    apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) (err_nonneg r)).mp
    rw [twice,twice,coarse_sq]
    apply le_trans _ (limit hc hs x j)
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    rw [hr]
    split
    · rename_i t
      have e : (played w c f g).V x j a b = false := h _ _ t.1 t.2
      rw [e,if_neg (by decide)]
    · exact ite_nonneg le_rfl (hc.nonneg _ _ _ _)
  intro i j b
  simp only [twice]
  apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) (err_nonneg r)).mp
  apply le_trans _ (limit hc hs i j)
  refine Phase3Gap.parity_le _ _ _ _ _ b (hr i j) ?_
  intro a b hv
  exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hv).1

#print axioms limit
#print axioms capture
end
end MIPStar.Connes.Phase3Small.Sharp
