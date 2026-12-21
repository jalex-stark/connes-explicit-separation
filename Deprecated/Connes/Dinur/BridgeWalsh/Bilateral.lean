import Connes.Dinur.BridgeWalsh.Bilateral
import Deprecated.Connes.Dinur.BridgePath.Extension
import Deprecated.Connes.Dinur.BridgeJoin.Charge

/-! Declarations formerly in `Connes.Dinur.BridgeWalsh.Bilateral` that no main theorem uses. -/

/-! Two paths, four old-data projections. All bounds are homogeneous in the
state. Each path has its own mask group and its own uniform question test. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgeWalsh.Cell
open MIPStar.Connes.Dinur.Bridge MIPStar.Connes.Dinur.BridgeJoin MIPStar.Connes.Dinur.BridgePath
open Matrix Finset
open scoped MatrixOrder Kronecker ComplexOrder
set_option maxHeartbeats 800000

variable {A B U V ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype A] [Fintype B] [Fintype U] [AddCommGroup U] [Fintype V] [AddCommGroup V]
    (P R : Cell U A B ι κ) (H : Twist U)
    (hsym : ∀ u w, H.bit u w = H.bit w u) (hinj : Function.Injective H.bit)
    {W W' : U → U → A → B → Bool} {v : ℝ} (hv : 0 ≤ v)
    (hp : UniformBound ι κ W v) (hr : UniformBound ι κ W' v)

include hsym hinj hv hp hr

variable (S T : Cell V A B ι κ) (K : Twist V)
    (ksym : ∀ u w, K.bit u w = K.bit w u) (kinj : Function.Injective K.bit)
    {F F' : V → V → A → B → Bool}
    (hs : UniformBound ι κ F v) (ht : UniformBound ι κ F' v)

include ksym kinj hs ht

/-- The unit-state form with average real endpoint overlap. -/
theorem bilateral_unit (hv1 : v < 1) (x : ι × κ → ℂ) (hx : BridgeJoin.sq x = 1) :
    Real.sqrt ((event x P.row P.col (P.data W) + event x R.row R.col (R.data W') +
      (event x S.row S.col (S.data F) + event x T.row T.col (T.data F'))) / 4) ≤
    Real.sqrt v +
      Real.sqrt (1-v) * Real.sqrt (1 - (ip x (P.cross R H *ᵥ x) + ip x (S.cross T K *ᵥ x))/2) := by
  have h := P.bilateral R H hsym hinj hv hp hr S T K ksym kinj hs ht hv1 x
  rw [P.chord_formula, S.chord_formula, hx, Real.sqrt_one, mul_one] at h
  convert h using 4
  ring

end MIPStar.Connes.Dinur.BridgeWalsh.Cell
