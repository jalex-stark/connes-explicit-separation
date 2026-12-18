module

public import Connes.Inset.Global
public import Connes.Inset.Pinch
public import Connes.Orbit.Support

@[expose] public section
/-!
# A sharper joint second moment

Use both omitted corners in the initial affine test. The zero central
pairing argument then gives M ≤ 4s² + L‖y‖₂. Since ‖y‖₂² ≤ M,
Young's inequality bounds M by (34s² + 9L²)/5.
-/
namespace MIPStar.Connes.Inset

open Matrix Microstate ConnesALT ConnesRound Block ThomGame.Analysis Crown
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ} [NeZero d] {A B : Alg d} {Y Z Z' : CMatrix d}
  {v w : UnitaryMatrix d} {δ r m : ℝ}

open WordPush (word reach)
open Terminal (Profile Regular)
variable {h : ℕ} [NeZero h] {G : Fin h → UnitaryMatrix d} {p : Profile}

open Orbit (Support joint transfer midpoint annihilate center)

theorem exact_gradient (Q : Resolution B) {F : Frame A} (W : Weights F) (c : Q.I → ℝ)
    (hc : ∀ z ∈ B, v.val * z = z * v.val) (h : Direct.Signed A B v r)
    (hb : w.val ∈ B) :
    let x := fun k => stat W (c k)
    let y := pinch Q x
    ∑ k, q (x k * Q.p k) ≤ 4*r^2 + Block.ip y (act w (act v y)) := by
  intro x y
  have u := joint Q F hc h w hb
  have ht := gradient u W c
  rw [identity Q x u.preserves (fun k => stat_adj W (c k))] at ht
  rw [←act_mul]
  change (∑ k, q (x k*Q.p k)) ≤ 4*r^2 + Block.ip y (conjBy (w*v).val y)
  linarith only [ht]

def moment (p : Profile) (δ r : ℝ) :=
  5*r^2 + (25/16)*(2*δ + (p.distance + tiny 16))^2

end
end MIPStar.Connes.Inset
