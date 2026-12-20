import Connes.Dinur.BridgeWalsh.Reduction
import Connes.Dinur.BridgeJoin.Unit

/-! Endpoint chords and the one-sided consequence for the closed trial.
The residual term is the nonnegative squared norm lost under the contraction. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgeWalsh
open MIPStar.Connes.Dinur.Bridge MIPStar.Connes.Dinur.BridgeJoin MIPStar.Connes.Dinur.BridgePath
open Matrix Finset
open scoped MatrixOrder Kronecker ComplexOrder
set_option maxHeartbeats 800000

lemma one_ineq {p q l r d D v : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hv : v ≤ 1) (hq : q ≤ p) (he : D = p - q + d) (hk : q - r ≤ v*p)
    (hs : Real.sqrt r ≤ Real.sqrt l + Real.sqrt d) :
    Real.sqrt (1-v) * Real.sqrt p ≤ Real.sqrt l + Real.sqrt D := by
  have hdD : d ≤ D := by linarith
  have hs2 := pow_le_pow_left₀ (Real.sqrt_nonneg r) hs 2
  have hle := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdD) (Real.sqrt_nonneg l)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hv), Real.sq_sqrt hp]
  linarith only [hs2, hle, he, hk, Real.sq_sqrt hr, Real.sq_sqrt hd,
    Real.sq_sqrt (hd.trans hdD)]

namespace Cell
variable {A B U ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype A] [Fintype B] [Fintype U] [AddCommGroup U]
    (P R : Cell U A B ι κ) (H : Twist U)

/-- Uniform, unnormalized, squared endpoint chord for the path P to R. -/
def chordSq (x : ι × κ → ℂ) : ℝ :=
  ∑ w, unif w * ∑ u, unif u * BridgeJoin.sq
    (P.rot H u w *ᵥ x - sgn (H.bit u w) • (R.rot H w u *ᵥ x))

theorem chord_cube {L V : Type} [AddGroup V] (S : Board L A B ι κ) (C : Grid L U V A B)
    (x : ι × κ → ℂ)
    (hr1 : P.row = S.row1) (hc2 : P.col = S.col2) (hr2 : R.row = S.row2) (hc1 : R.col = S.col1)
    (ha : ∀ a u, (C.a a).bit u = H.bit u (P.s a))
    (hd' : ∀ b w, (C.d' b).bit w = H.bit w (P.t b))
    (hd : ∀ a w, (C.d a).bit w = H.bit w (R.s a))
    (ha' : ∀ b u, (C.a' b).bit u = H.bit u (R.t b)) :
    P.chordSq R H x = S.cubeMean C H x unif := by
  simp only [chordSq, rot, left, right, hr1, hc2, hr2, hc1, Board.cubeMean,
    Board.endpoint, chord_sq, Board.start, Board.finish, BridgePath.joint, Grid.cube, Grid.mask,
    ha, hd', hd, ha', kronecker_smul, Matrix.smul_mulVec]

theorem cross_pairing (x : ι × κ → ℂ) :
    ip x (P.cross R H *ᵥ x) =
      ∑ w, unif w * ∑ u, unif u *
        ip (P.rot H u w *ᵥ x) (sgn (H.bit u w) • (R.rot H w u *ᵥ x)) := by
  simp only [cross, sum_mulVec, Matrix.smul_mulVec, ip_sum_r, ip_smul_r,
    ip_adj, rot_star, mulVec_mulVec]

theorem chord_formula (x : ι × κ → ℂ) :
    P.chordSq R H x = 2 * BridgeJoin.sq x - 2 * ip x (P.cross R H *ᵥ x) := by
  have hs (b : Bool) : (sgn b) ^ 2 = 1 := by cases b <;> norm_num [sgn]
  rw [P.cross_pairing R H, chordSq]
  simp only [sq_sub, sq_scale, hs, one_mul, sq_unit (P.rot_unit H _ _), sq_unit (R.rot_unit H _ _),
    mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, unif_total]
  simp only [Finset.mul_sum, mul_left_comm (2 : ℝ) (unif _)]
  ring

/-- The one-event estimate for cell 12 on a single, possibly unnormalized vector. -/
theorem closed (hsym : ∀ u w, H.bit u w = H.bit w u) (hinj : Function.Injective H.bit)
    {W : U → U → A → B → Bool} {v : ℝ} (h : UniformBound ι κ W v) (hv : v ≤ 1)
    (x : ι × κ → ℂ) :
    Real.sqrt (1-v) * Real.sqrt (BridgeJoin.sq x) ≤
      Real.sqrt (event x P.row P.col (fun a b => !(P.data W a b))) + Real.sqrt (P.chordSq R H x) := by
  let y := P.cross R H *ᵥ x
  have hq : BridgeJoin.sq y ≤ BridgeJoin.sq x := by
    simpa only [one_mul] using P.cross_small R H x
  have hk : event y P.row P.col (P.data W) ≤ v * BridgeJoin.sq x := by
    have h' := P.restricted R H hsym hinj h x
    rw [← mulVec_mulVec, P.win_sq] at h'
    exact h'
  have he : P.chordSq R H x = BridgeJoin.sq x - BridgeJoin.sq y + BridgeJoin.sq (y-x) := by
    rw [P.chord_formula, sq_sub, ip_sym y x]
    unfold y
    ring
  refine one_ineq (sq_nonnegative _) (event_nn _ _ _ _) (sq_nonnegative _)
    hv hq he ?_ (event_shift y x P.row P.col (fun a b => !(P.data W a b)))
  rw [complement, sub_sub_cancel]
  exact hk

end Cell
#print axioms Cell.chord_cube
#print axioms Cell.chord_formula
#print axioms Cell.closed
end MIPStar.Connes.Dinur.BridgeWalsh
