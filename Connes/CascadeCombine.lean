module

public import Connes.CascadeBudget

@[expose] public section
/-! CASCADE §3. A superlinear gain in the number of correct bits
when the source tolerance is much smaller than the starting error. -/
namespace MIPStar.Connes.Cascade

open ThomGame.Analysis Crown Finset
open Accel (Estimate cost_move)

variable {d h n : ℕ} {Z X Y : CMatrix d} {q e : ℝ}
  {U : Fin h → UnitaryMatrix d} {V : Fin 6 → UnitaryMatrix d}
  {G : Fin 9 → UnitaryMatrix d} {L : Fin 5 → UnitaryMatrix d} {r : UnitaryMatrix d}

structure Motion (G : Fin 9 → UnitaryMatrix d) (q : ℝ) (Z Y : CMatrix d) : Prop where
  distance : hsNorm (Z-Y) ≤ 486*Real.sqrt (cost G Z) + 2^22*q
  gain : cost G Y ≤ 2^30*Real.sqrt (cost G Z)*q + 2^44*q^2

theorem finish (hq : 0 ≤ q) (he : 0 ≤ e) (first : ∀ i, G (Fin.castAdd 4 i) = L i)
    (a : ∀ i, disp (L i) Y ≤ 20*(16*q))
    (b : ∀ i, disp (G i) Y ^ 2 ≤ 9400000000*e*q + 110000000000000*q^2) :
    cost G Y ≤ 2^30*e*q + 2^44*q^2 := by
  have u := sum_le_sum (s := univ) (fun i _ => pow_le_pow_left₀ (disp_pos _ _) (a i) 2)
  have v := sum_le_sum (s := univ) (fun i _ => b (Fin.natAdd 5 (i : Fin 4)))
  have t := (Fin.sum_univ_add (a := 5) (b := 4)
    (fun i => disp (G i) Y ^ 2)).symm.trans (cost_sum G Y)
  simp only [first,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at u v t
  linarith only [u,v,t,sq_nonneg q,mul_nonneg he hq]

variable [NeZero d] [NeZero h]

end MIPStar.Connes.Cascade
