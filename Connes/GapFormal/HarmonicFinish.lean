import Connes.GapFormal.HarmonicAbsorb

/-! costblock.tex eq:blockprice with costrest.tex and costweighted.tex deductions. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 600000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage


namespace Harmonic
open Fee Bill Flow BridgeLift Ramp
open scoped Matrix.Norms.L2Operator

open Real
variable {x y c : ℝ}

variable {I J K Z E M V C T Z₀ B : ℝ}


/-- Combine the variance, mismatch and movement bounds into one charge (eq:blockprice). -/
lemma aggregate (m : 0 ≤ M) (i : 0 ≤ I) (j : 0 ≤ J) (v : 0 ≤ V) (e : 0 ≤ E)
    (u : I ≤ 4*M) (w : J ≤ 4*M) (p : I+J ≤ 2417/1000*(2*M) + (1/3)*(2*Z))
    (s : √K ≤ √J+√V) (l : √V ≤ √(2*(Grove.h*E)) + √(W.s₀*(V+I))) (d : C ≤ I+V+K) :
    C ≤ 2*((1417/1000+1080244/1000000)*M + 24684/10000000*E + Z/3) := by
  have a := (sqrt_le_iff.mp s).2
  have b := mul_le_mul_of_nonneg_right (root_cap m w) (sqrt_nonneg V)
  have g := absorb_sq m i v e u l
  linarith only [d,p,a,b,g,sq_sqrt j,sq_sqrt v,sq_sqrt m]

/-- Settle the weighted separate and whole tests against the available prices (eq:blockprice). -/
lemma settle (m : 0 ≤ M) (e : 0 ≤ E) (z : 0 ≤ Z)
    (c : C ≤ 2*((1417/1000+1080244/1000000)*M + 24684/10000000*E + Z/3))
    (u : 2*T ≤ C) (w : 2*B ≤ C + Z₀) :
    lam*(B+(mult-1)*T) + mult*(1-keep)*E ≤
      c₀*M + lam/2*Z₀ + (mult-θ)*lam/2*(E+Z) := by
  unfold lam mult keep θ c₀
  linarith only [u,w,c,m,e,z]

#print axioms aggregate
#print axioms settle
end Harmonic
end Grove
end MIPStar.GapFormal.ScalePrice
