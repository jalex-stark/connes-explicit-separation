module

public import Connes.HeatCycle

@[expose] public section
/-! HEAT §4. A new uniform energy gain. The old iteration estimate
applies with the input error reduced by a factor of 512. -/
namespace MIPStar.Connes.Heat
open ThomGame.Analysis Crown Weighted Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d n s : ℕ} [NeZero d] {B : Six d} {δ : ℝ}

theorem shrink {e q a : ℝ} (he : 0 ≤ e) (hq : 0 ≤ q)
    (h : a ≤ 2^20*e*q + 2^25*q^2) :
    Real.sqrt a ≤ 3/8*e + 720000*q := by
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity,by
    linarith only [h,sq_nonneg (3/8*e - 700000*q),mul_nonneg he hq,sq_nonneg q]⟩

namespace Control
variable (g : Control B δ s) (hn : n = 2^14)
include g hn

theorem gain (Z : CMatrix d) (hz : matrixOpNorm Z ≤ 1) :
    cost B.G (B.channel n Z) ≤
      2^20*Real.sqrt (cost B.G Z)*tiny s + 2^25*tiny s^2 := by
  let Y := B.channel n Z
  have a := g.a.after (g.lamp_energy hn Z hz)
  have u := sum_le_sum (s:=univ) (fun i _ => g.crossing hn Z hz i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at u
  have t := (Fin.sum_univ_add (a:=5) (b:=4) (fun i => disp (B.G i) Y ^ 2)).symm.trans
    (cost_sum B.G Y)
  have first (i : Fin 5) : B.G (Fin.castAdd 4 i) = B.H i := by fin_cases i <;> rfl
  simp only [first,Nat.cast_ofNat] at t
  unfold totalFive at a
  dsimp only [Y] at t
  linarith only [t,a,u,sq_nonneg (tiny s),mul_nonneg (Real.sqrt_nonneg (cost B.G Z)) (tiny_pos s).le]

theorem active : Cascade.Active B.G (B.channel n) (tiny (s+9)) := by
  refine ⟨B.channel_one n,B.channel_trace n,?_,?_⟩
  · intro X hx
    rw [Six.channel_eq]
    exact heat_op _ _ (rotate_op _ (heat_op _ _ hx))
  intro X hx
  have t := (reach hn g.a g.u g.v g.hd X hx).1
  have w := g.gain hn X hx
  unfold toll at t
  rw [← tiny_shift s 9] at t w
  refine ⟨?_,?_⟩
  · linarith only [t,Real.sqrt_nonneg (cost B.G X),tiny_pos (s+9)]
  · linarith only [w,sq_nonneg (tiny (s+9)),
      mul_nonneg (Real.sqrt_nonneg (cost B.G X)) (tiny_pos (s+9)).le]

theorem travel (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) (j : ℕ) :
    hsNorm (X - chain (B.channel n) j X) + 256*Real.sqrt (cost B.G (chain (B.channel n) j X)) ≤
      256*Real.sqrt (cost B.G X) + j*((4200+256*720000)*tiny s) := by
  induction j with
  | zero =>
    change hsNorm (X-X) + 256 * Real.sqrt (cost B.G X) ≤ _
    rw [sub_self,hsNorm_zero,zero_add,Nat.cast_zero,zero_mul,add_zero]
  | succ j ih =>
    let Z := chain (B.channel n) j X
    have ht := (g.active hn).contracts j _ hx
    have m := (reach hn g.a g.u g.v g.hd Z ht).1
    unfold toll at m
    have y := shrink (Real.sqrt_nonneg _) (tiny_pos _).le (g.gain hn Z ht)
    rw [Nat.cast_succ,chain_last]
    dsimp only [Z] at m y
    linarith only [ih,triangle X (chain (B.channel n) j X) (B.channel n (chain (B.channel n) j X)),
      m,y,Real.sqrt_nonneg (cost B.G (chain (B.channel n) j X))]

#print axioms gain
#print axioms travel
end Control
end MIPStar.Connes.Heat
