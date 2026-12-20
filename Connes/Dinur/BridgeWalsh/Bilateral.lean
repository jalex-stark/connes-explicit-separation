import Connes.Dinur.BridgeWalsh.Direct
import Connes.Dinur.BridgeWalsh.One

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

def trial : Trial ((ι × κ) ⊕ (ι × κ)) v :=
  crossed (P.cross R H) (P.win (P.data W)) (R.win (R.data W'))
    (P.cross_small R H) (P.win_star _) (P.win_proj _) (R.win_star _) (R.win_proj _)
    (by rw [P.cross_star R H hsym]; exact (P.both R H hsym hinj hv hp hr).1)
    (by
      have he := ((P.both R H hsym hinj hv hp hr).2).adjoint hv
      rw [conjTranspose_mul, R.cross_star P H hsym, R.win_star] at he
      exact he)

lemma trial_accepted (x : ι × κ → ℂ) :
    (P.trial R H hsym hinj hv hp hr).accepted (Sum.elim x x) =
    event x P.row P.col (P.data W) + event x R.row R.col (R.data W') := by
  simp only [Trial.accepted, trial, crossed, fromBlocks_mulVec, zero_mulVec, add_zero, zero_add,
    sq_elim, Function.comp_def, Sum.elim_inl, Sum.elim_inr, P.win_sq, R.win_sq]

lemma trial_deficit (x : ι × κ → ℂ) :
    (P.trial R H hsym hinj hv hp hr).deficit (Sum.elim x x) = P.chordSq R H x := by
  have he : ip x ((P.cross R H)ᴴ *ᵥ x) = ip x (P.cross R H *ᵥ x) := by
    rw [← ip_adj, ip_sym]
  simp only [Trial.deficit, trial, crossed, fromBlocks_mulVec, zero_mulVec, add_zero, zero_add,
    ip_elim, sq_elim, Function.comp_def, Sum.elim_inl, Sum.elim_inr, P.chord_formula R H, he]
  ring

variable (S T : Cell V A B ι κ) (K : Twist V)
    (ksym : ∀ u w, K.bit u w = K.bit w u) (kinj : Function.Injective K.bit)
    {F F' : V → V → A → B → Bool}
    (hs : UniformBound ι κ F v) (ht : UniformBound ι κ F' v)

include ksym kinj hs ht

/-- Bilateral estimate in squared-chord units for two paths. -/
theorem bilateral (hv1 : v < 1) (x : ι × κ → ℂ) :
    Real.sqrt ((event x P.row P.col (P.data W) + event x R.row R.col (R.data W') +
      (event x S.row S.col (S.data F) + event x T.row T.col (T.data F'))) / 4) ≤
    Real.sqrt v * Real.sqrt (BridgeJoin.sq x) +
      Real.sqrt (1-v) * Real.sqrt ((P.chordSq R H x + S.chordSq T K x)/4) := by
  have h := Trial.two (P.trial R H hsym hinj hv hp hr) (S.trial T K ksym kinj hv hs ht)
    hv hv1 (Sum.elim x x) (Sum.elim x x)
  rw [trial_accepted, trial_accepted, trial_deficit, trial_deficit, sq_elim,
    show (BridgeJoin.sq x + BridgeJoin.sq x + (BridgeJoin.sq x + BridgeJoin.sq x)) / 4 =
      BridgeJoin.sq x by ring] at h
  exact h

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

#print axioms bilateral
#print axioms bilateral_unit
end MIPStar.Connes.Dinur.BridgeWalsh.Cell
