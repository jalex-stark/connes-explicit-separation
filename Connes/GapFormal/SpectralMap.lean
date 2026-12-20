import Connes.GapFormal.GroveCurve

/-! Dinur/paper/costgrove.tex. Finite functional calculus on a
positive operator and eigenprojections replaced by arbitrary effects. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 450000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

open BridgeLift
variable {X : Op ι} (h : 0 ≤ X)

/-- Evaluate arbitrary real functions on the finite spectrum (sec:grove). -/
def fc : (ℝ → ℝ) →ₐ[ℝ] Op ι where
  toFun f := act h (f ∘ eig h)
  map_one' := map_one (act h)
  map_zero' := map_zero (act h)
  map_add' f g := map_add (act h) (f ∘ eig h) (g ∘ eig h)
  map_mul' f g := map_mul (act h) (f ∘ eig h) (g ∘ eig h)
  commutes' r := (act h).commutes r

/-- The identity function recovers the operator (sec:grove). -/
lemma fc_id : fc h id = X := act_eig h

/-- A real spectral function gives a Hermitian operator (sec:grove). -/
lemma fc_herm (f : ℝ → ℝ) : (fc h f)ᴴ = fc h f := act_hermitian h _

/-- Pointwise order on the spectrum implies operator order (sec:grove). -/
lemma fc_le {f g : ℝ → ℝ} (e : ∀ i, f (eig h i) ≤ g (eig h i)) :
    fc h f ≤ fc h g := act_mono h (show f ∘ eig h ≤ g ∘ eig h from e)

/-- Two functions of the same operator commute (sec:grove). -/
lemma fc_comm (f g : ℝ → ℝ) : Commute (fc h f) (fc h g) :=
  (Commute.all f g).map (fc h)

/-- A spectral function commutes with its argument (sec:grove). -/
lemma fc_comm_x (f : ℝ → ℝ) : Commute (fc h f) X := by
  have g := fc_comm h f id
  rw [fc_id] at g
  exact g

/-- A left eigenoperator evaluates a spectral function at its eigenvalue (sec:grove). -/
lemma fc_point (f : ℝ → ℝ) {Y : Op ι} {a : ℝ} (g : Y * X = a • Y) :
    Y * fc h f = f a • Y := by
  let d := fun x => (f x-f a)/(x-a)
  have e : f = f a • (1:ℝ → ℝ) + (id-a • (1:ℝ → ℝ))*d := by
    funext x
    change f x = f a * 1 + (x-a*1)*((f x-f a)/(x-a))
    by_cases k : x = a
    · simp [k]
    · rw [mul_one,mul_one,mul_div_cancel₀ _ (sub_ne_zero.mpr k)]; ring
  conv_lhs => rw [e]
  rw [map_add,map_mul,map_sub,map_smul,map_smul,map_one,fc_id,
    Matrix.mul_add,← Matrix.mul_assoc,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,
    Matrix.mul_smul,Matrix.mul_one,g,sub_self,Matrix.zero_mul,add_zero]

#print axioms fc_id
#print axioms fc_le
#print axioms fc_point
end Grove
end MIPStar.GapFormal.ScalePrice
