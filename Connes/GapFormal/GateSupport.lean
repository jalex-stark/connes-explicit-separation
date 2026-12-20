import Connes.GapFormal.GateSpectrum

/-! Dinur/paper/costdecode.tex eq:cutoff. The array supported
on the readout hit incurs only √h after projection and averaging. -/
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
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]

/-- Bound the squared norm of a mean by support probability times mean energy (eq:cutoff). -/
lemma sparse_mean (p : Draw A) (t : A → Bool) (u : A → ι → ℂ)
    (e : ∀ a, t a = false → u a = 0) :
    N₂ (p.mean u) ≤ rate p t * p.E (fun a => N₂ (u a)) := by
  let f : A → ℝ := fun a => if t a then 1 else 0
  let m := p.mean u
  have g (a) : 0 ≤ f a := by unfold f; split <;> simp
  have k (a) : ip m (u a) ≤ √(f a*N₂ m)*√(N₂ (u a)) := by
    rw [← sqrt_mul (mul_nonneg (g _) (sq_nonnegative _))]
    apply le_sqrt_of_sq_le
    cases ht : t a
    · simp [e a ht,ip,BridgeJoin.sq]
    · simpa only [f,ht,if_true,one_mul] using cauchy m (u a)
  have b := p.cs (fun a => mul_nonneg (g a) (sq_nonnegative m))
    (fun _ => sq_nonnegative _) k
  rw [← Draw.mean_ip,Draw.scale',← sqrt_mul (mul_nonneg (p.nn g) (sq_nonnegative _))] at b
  change N₂ m ≤ √(p.E f*N₂ m*p.E (fun a => N₂ (u a))) at b
  rcases (sq_nonnegative m).eq_or_lt with r|r
  · change N₂ m ≤ _
    rw [← r]
    exact mul_nonneg (p.nn g) (p.nn fun _ => sq_nonnegative _)
  apply le_of_mul_le_mul_left _ r
  have b' := (le_sqrt r.le (mul_nonneg
    (mul_nonneg (p.nn g) r.le) (p.nn fun a => sq_nonnegative (u a)))).mp b
  rw [pow_two,mul_comm (p.E f),mul_assoc] at b'
  exact b'

namespace Gate
variable [DecidableEq ι] (d : Gate A B ι) (u : A → ι → ℂ)

/-- An unmatched answer component vanishes on a supported array (eq:cutoff). -/
lemma off (e : ∀ a, d.test a *ᵥ u a = u a) (b : B) (a : A) (k : d.hit a b = false) :
    d.Q.E b *ᵥ u a = 0 := by
  have g := congrArg Matrix.conjTranspose (select_apply d.Q (d.hit a) b)
  rw [if_neg (by simp [k]),conjTranspose_zero,conjTranspose_mul,
    (d.Q.pos b).posSemidef.isHermitian.eq,select_star] at g
  rw [← e a,mulVec_mulVec,test,g,zero_mulVec]

/-- The mismatch of a supported mean costs at most the cutoff times its energy (eq:cutoff). -/
theorem supported (e : ∀ a, d.test a *ᵥ u a = u a) :
    d.bad (d.p.mean u) ≤ h*d.p.E (fun a => N₂ (u a)) := by
  have y : d.p.E (fun a => N₂ (u a)) =
      ∑ b, d.p.E (fun a => N₂ (d.Q.E b *ᵥ u a)) := by
    rw [← Draw.sum]
    simp only [Leakage.resolve]
  rw [bad_eq,y,Finset.mul_sum]
  refine sum_le_sum fun b _ => ?_
  have r : d.Q.E b *ᵥ d.p.mean u = d.p.mean (fun a => d.Q.E b *ᵥ u a) := by
    simp only [Draw.mean,Matrix.mulVec_smul,mulVec_sum]
  rw [r]
  have k := sparse_mean d.p (fun a => d.hit a b) _ (d.off u e b)
  have z : (1-d.prob b)*d.prob b ≤ h := by
    rcases (show d.prob b ≤ h ∨ d.prob b = 1 from d.few b) with p|p
    · nlinarith [sq_nonneg (d.prob b)]
    · rw [p]; simpa using h_pos.le
  refine (mul_le_mul_of_nonneg_left k (sub_nonneg.mpr (d.prob_le b))).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right z (d.p.nn fun _ => sq_nonnegative _)

end Gate
#print axioms sparse_mean
#print axioms Gate.supported
end Grove
end MIPStar.GapFormal.ScalePrice
