module

public import Connes.Accel.Polar

@[expose] public section
/-! A one-block estimate shared by both presentations. In the first
five positions use the direct displacement estimate. In the other
positions use one-sided propagation at the middle point. -/
namespace MIPStar.Connes.Accel
open ThomGame.Analysis Crown

variable {d h n : ℕ} {Z X Y : CMatrix d} {q : ℝ}
  {U : Fin h → UnitaryMatrix d} {V : Fin 6 → UnitaryMatrix d}
  {G : Fin 9 → UnitaryMatrix d} {L : Fin 5 → UnitaryMatrix d} {r : UnitaryMatrix d}

structure Motion (G : Fin 9 → UnitaryMatrix d) (q : ℝ) (Z Y : CMatrix d) : Prop where
  distance : hsNorm (Z-Y) ≤ 640*Real.sqrt (cost G Z) + 2^22*q
  gain : Real.sqrt (cost G Y) ≤ Real.sqrt (cost G Z)/4 + 2^34*q

variable [NeZero d] [NeZero h]

theorem combine (hn : n ≤ 2^21) (hq : 0 ≤ q)
    (u : Estimate U n q Z) (v : Estimate V n q Z) (w : Estimate U n q X)
    (hx : X = rotateMap r (heat V n Z)) (hy : Y = heat U n X)
    (spare : 46*Real.sqrt (cost U Z)+46*Real.sqrt (cost V Z)+disp r Z ≤
      976*Real.sqrt (cost G Z))
    (rot : disp r Z ≤ 6*Real.sqrt (cost G Z))
    (hc : ∀ A, cost U A ≤ 6 * ∑ i, disp (L i) A ^ 2)
    (lower : ∀ A i, disp (L i) A ^ 2 ≤ 380 * cost U A)
    (cases : (∀ i, disp (L i) Y ≤ 20*(16*q)) → ∀ i,
      disp (G i) Y ≤ 20*(16*q) ∨ disp (G i) X ≤ 9*(16*q))
    (prop : (∀ i, disp (L i) Y ≤ 20*(16*q)) → ∀ j i,
      disp (L i) (act (G j)⁻¹ Y) ≤ 512*(16*q)) : Motion G q Z Y := by
  let e := Real.sqrt (cost G Z)
  have he : 0 ≤ e := Real.sqrt_nonneg _
  have budget : 30*Real.sqrt (cost U Z)+30*Real.sqrt (cost V Z)+disp r Z ≤ 640*e := by
    unfold e
    linarith only [spare,rot,Real.sqrt_nonneg (cost G Z)]
  have k : (n:ℝ)*q ≤ 2^21*q :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hq
  have m : hsNorm (Z-X) ≤ disp r Z + hsNorm (Z-heat V n Z) := by
    rw [hx]
    exact rotate_dist _ _ _
  have a : hsNorm (Z-X) + 30*Real.sqrt (cost U Z) ≤ 640*e+2^21*q := by
    linarith only [m,budget,v.dist,k]
  have b : hsNorm (Z-Y) ≤ 640*e+2^22*q := by
    have t := triangle Z (heat U n Z) (heat U n X)
    rw [← map_sub] at t
    have l : hsNorm (heat U n (Z-X)) ≤ hsNorm (Z-X) :=
      matrixLazyMarkov_pow_hsNorm_le _ _ _
    rw [hy]
    linarith only [t,l,u.dist,a,k]
  have c : Real.sqrt (cost U X) ≤ 640*e+2^21*q := by
    linarith only [cost_move U Z X,a,Real.sqrt_nonneg (cost U Z)]
  have f : hsNorm (X - heat U n X) ≤ 1280*e+3*2^21*q := by
    have t := triangle X Z Y
    rw [hsNorm_sub_comm X Z] at t
    rw [← hy]
    linarith only [t,a,b,Real.sqrt_nonneg (cost U Z)]
  have p : ∀ i, disp (L i) Y ≤ 20*(16*q) := by
    rw [hy]
    intro i
    apply (sq_le_sq₀ (disp_pos _ _) (by positivity)).mp
    linarith only [lower (heat U n X) i,cost_upper w.root,cost_pos U (heat U n X)]
  refine ⟨b,?_⟩
  have t (i : Fin 9) : disp (G i) Y ≤ e/2+2^35*q := by
    rcases cases p i with l | l
    · linarith only [l,he,hq]
    · have k := prop p i
      rw [hy] at p k ⊢
      exact w.relative_one hn hq he hc c f _ l p k
  exact (cost_sup _ _ t).trans_eq (by unfold e; ring)

#print axioms combine
end MIPStar.Connes.Accel
