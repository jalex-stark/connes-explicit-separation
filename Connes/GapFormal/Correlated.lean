import Connes.GapFormal.CorrelatedProduct

/-! Dinur/paper/correl.tex, lem:correlated. The general product proof
specializes directly since the product of a constant family is Game.pow. -/
namespace MIPStar.GapFormal
variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty A] [Nonempty B]

/-- Target 1. Dinur/paper/correl.tex, lem:correlated and paper/game.tex.
The repeated game is Game.pow, on independent copies of the possibly dependent pair. -/
theorem correlated_power (G : Game X Y A B) {ρ δ : ℝ} {h : ℕ}
    (cmp : Comparison G) (mc : Correlation G ρ)
    (hr : 0 ≤ ρ) (hr' : ρ < 1) (hd : 0 ≤ δ)
    (hq : G.qValue ≤ 1 - δ) (hc : G.coValue = 1) (hh : 0 < h) :
    (G.pow (2*h)).coValue = 1 ∧
    (G.pow (2*h)).qValue ≤ Real.exp (-(2*(h:ℝ)*δ/(3*(1+2/(1-ρ))))) :=
  correlated_product (fun _ : Fin (2*h) => G) (fun _ => cmp) (fun _ => mc)
    hr hr' hd (fun _ => hq) (fun _ => hc) hh

end MIPStar.GapFormal
