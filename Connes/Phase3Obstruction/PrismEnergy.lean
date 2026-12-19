import Connes.Phase3Obstruction.PrismSites

/-!
Separate the lamp directions in the energy. Their higher weight here
only affects the first step of each cycle, because the lamp heat
gives a much stronger estimate on its own output.
-/
namespace MIPStar.Connes.Phase3Obstruction.Prism
open AltPort Crown Weighted Heat Hinge Accel Finset ConnesSeven
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 730000
set_option maxRecDepth 16000
variable {d n : ℕ} {B : Base d} {X : CMatrix d} {q : ℝ}

noncomputable def energy (B : Base d) (X : CMatrix d) := cost B.G X + 5/9 * cost B.H X

theorem bound (B : Base d) (X : CMatrix d) :
    cost B.G X ≤ energy B X ∧ energy B X ≤ 2 * cost B.G X := by
  unfold energy
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (cost_pos B.H X))
  · linarith only [B.split_cost X,sq_nonneg (disp B.r X),sq_nonneg (disp B.t X),
      sq_nonneg (disp B.u X),sq_nonneg (disp B.v X)]

theorem pos (B : Base d) (X : CMatrix d) : 0 ≤ energy B X :=
  (cost_pos _ _).trans (bound B X).1

variable [NeZero d]

theorem price (hp : 0 ≤ X) (h : Brisk.first B n X ≤ q^2) :
    shearPrice B X ≤ 576*q^2 := by
  have w := (Credit.lanes (Brisk.readFirst hp h).1).1
  have z := single_le_sum (s:=univ) (f:=fun t : Fin (n+1) => evaluate (shearPrice B) (heat B.shears t.val X))
    (fun t _ => shearPositive B ((sound_heat B.shears t.val).pos hp)) (mem_univ 0)
  have y := z.trans w
  dsimp only at y
  rw [show heat B.shears ((0:Fin (n+1)).val) X = X from track_zero B n X,evaluate] at y
  linarith only [y]

theorem shears (hp : 0 ≤ X) (hu : X ≤ 1) (h : Brisk.first B n X ≤ q^2) :
    24*cost B.shears X ≤ 838/100*(disp B.t X ^ 2 + disp B.u X ^ 2 + disp B.v X ^ 2) +
      294000000*q^2 := by
  have l := cost_sum B.shears X
  simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero,Nat.cast_ofNat] at l
  change disp B.t X ^ 2 + (disp (ck B.t B.u) X ^ 2 + (disp (ck B.u B.v) X ^ 2 +
    (disp B.u X ^ 2 + (disp B.v X ^ 2 + disp (ck B.v B.t) X ^ 2)))) =
      4 * 6 * cost B.shears X at l
  obtain ⟨a,b,c,e,f,g⟩ := sites hp hu (price hp h)
  unfold Base.p at a b
  unfold Base.q at c e
  linarith only [l,a,b,c,e,f,g,central B.t B.u X,central B.u B.v X,central B.v B.t X,sq_nonneg q]

#print axioms shears
end MIPStar.Connes.Phase3Obstruction.Prism
