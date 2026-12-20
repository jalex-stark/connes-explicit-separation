import Connes.GapFormal.RepeatedMean

/-! Dinur/paper/costenergy.tex eq:wordtransfer and costgrove.tex.
Power bounds without strict positivity or a support hypothesis. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

open BridgeLift
variable {X : Op ι} (h : 0 ≤ X) (k : X ≤ 1) (j : ℕ)

include h in
/-- Bound the loss of a power of a positive contraction by the length times its loss
(eq:wordtransfer). -/
theorem power_loss : 1-X^j ≤ (j:ℝ) • (1-X) := by
  have a : fc h (1-id^j) ≤ fc h ((j:ℝ) • (1-id)) := by
    refine fc_le h fun i => ?_
    change 1-(eig h i)^j ≤ (j:ℝ)*(1-eig h i)
    have g := one_add_mul_le_pow (show -2 ≤ eig h i-1 by linarith [eig_nonneg h i]) j
    rw [show 1+(eig h i-1) = eig h i by ring] at g
    linarith
  rwa [map_sub,map_one,map_pow,fc_id,map_smul,map_sub,map_one,fc_id] at a

include h k in
/-- Bound a powered sandwich of the one-step loss product (eq:wordtransfer). -/
lemma power_sandwich : X^j*((1-X)*X)*X^j ≤ 1-X := by
  have a : fc h (id^j*((1-id)*id)*id^j) ≤ fc h (1-id) := by
    refine fc_le h fun i => ?_
    let x := eig h i
    change x^j*((1-x)*x)*x^j ≤ 1-x
    have p : 0 ≤ x := eig_nonneg h _
    have q : x ≤ 1 := spectrum_upper h k _
    calc
      _ = (1-x)*x^(j+1+j) := by rw [pow_add,pow_succ]; ring
      _ ≤ _ := mul_le_of_le_one_right (sub_nonneg.mpr q) (pow_le_one₀ p q)
  simpa only [map_mul,map_pow,map_sub,map_one,fc_id] using a

variable [Nonempty F] {S : Scan F ι} {f : A → Point F → F}
  (m : Player S f) (a : A)
local notation "M₀" => (prediction S f a)

omit [Fintype A] in
/-- Every power of a prediction effect is Hermitian (eq:wordtransfer). -/
lemma power_herm : (M₀^j)ᴴ = M₀^j := by
  rw [conjTranspose_pow,(prediction_pos S f a).posSemidef.isHermitian.eq]

/-- Bound the residual between nonempty prediction powers by label failure (eq:wordtransfer). -/
theorem full_compression :
    M₀^(j+1)*m.W*M₀^(j+1) ≤ missLabel S f a := by
  have t := sandwich_le (m.compression a) (power_herm (S:=S) (f:=f) j a)
  refine le_trans ?_ (t.trans (power_sandwich (prediction_pos S f a) (prediction_cap S f a) j))
  rw [pow_succ]
  conv_lhs => rhs; rw [← pow_succ,pow_succ']
  simp only [Matrix.mul_assoc,le_refl]

#print axioms power_loss
#print axioms full_compression
end Grove
end MIPStar.GapFormal.ScalePrice
