import Connes.GapFormal.Covariance

/-! Dinur/paper/costexpose.tex, eq:nu. Change the one-coordinate law on
the actual joint play. The fresh position is uniform outside the exposed set. -/
noncomputable section
namespace MIPStar.GapFormal.Signal
open Finset
open scoped Classical
set_option maxHeartbeats 1000000

variable {n j : ℕ} {X Y A B ι κ : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (G : Game X Y A B) (S : Play n X Y A B ι κ)

/-- Pass probability on the chosen subset, conditional on both whole words (eq:nu). -/
def given (T : Finset (Fin n)) (z : Sample n X Y) : ℝ :=
  ∑ u, ∑ v, if AllAt G T z u v then
    S.corr (fun i => (z i).1) (fun i => (z i).2) u v else 0

/-- Conditional survival given a question string lies in the unit interval (eq:nu). -/
lemma given_interval (T : Finset (Fin n)) (z : Sample n X Y) :
    given G S T z ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact sum_nonneg fun u _ => sum_nonneg fun v _ => by
      split <;> [exact S.corr_isProb.nonneg ..; exact le_rfl]
  · rw [← S.corr_isProb.sum_eq_one (fun i => (z i).1) (fun i => (z i).2)]
    exact sum_le_sum fun u _ => sum_le_sum fun v _ => by
      split <;> [exact le_rfl; exact S.corr_isProb.nonneg ..]

/-- The changed pass mass before averaging over the fresh coordinate (eq:nu). -/
def tilted (w : X → Y → ℝ) (T : Finset (Fin n)) (i : Fin n) :=
  expect G fun z => w (z i).1 (z i).2 * given G S T z

/-- Sum over fresh positions and average over exposed subsets (eq:nu). -/
def tiltSum (w : X → Y → ℝ) (j : ℕ) :=
  layer j fun T => ∑ i ∈ Tᶜ, tilted G S w T i

/-- Express the shift in mean by the sum of tilted coordinate terms (eq:nu). -/
private lemma change_mean (w : X → Y → ℝ) (T : Finset (Fin n)) :
    expect G (fun z => given G S T z * fluctuation (fun x y => 1-w x y) Tᶜ z) =
      (Tᶜ.card:ℝ) * survive G S T - ∑ i ∈ Tᶜ, tilted G S w T i := by
  unfold tilted
  rw [← expect_finite G Tᶜ (fun i z => w (z i).1 (z i).2 * given G S T z)]
  change _ = _ * expect G (given G S T) - _
  rw [← expect_scale, ← expect_sub]
  congr 1
  funext z
  simp only [fluctuation,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,sub_mul,
    sum_mul, mul_comm (given G S T z)]

/-- The shifted square bound for the mass of surviving play. A prescribed change of law can use
either local density or their mean (eq:nu). -/
theorem tilt_covariance (ht : G.total ≠ 0) (hj : j < n) (w : X → Y → ℝ)
    (hw : avg G w = 1) {σ : ℝ} (hv : avg G (fun x y => (1-w x y)^2) ≤ σ) :
    let p := layer j (survive G S)
    ((n:ℝ)-j)*(p - tiltSum G S w j / ((n:ℝ)-j))^2 ≤ σ * (p*(1-p)) := by
  let m := (n:ℝ)-j
  have hm : 0 < m := sub_pos.mpr (by exact_mod_cast hj)
  let p := layer j (survive G S)
  have he : mixed G j (fun T z => given G S T z *
      fluctuation (fun x y => 1-w x y) Tᶜ z) = m*p - tiltSum G S w j := by
    rw [mixed, tiltSum, show m*p = m * layer j (survive G S) from rfl,
      ← layer_scale, ← layer_sub]
    unfold layer
    congr 1
    refine sum_congr rfl fun T hT => ?_
    dsimp only
    rw [change_mean,compl_size (mem_sets.mp hT)]
  have h := covariance G ht hj.le w hw hv (given G S) (given_interval G S)
  rw [he] at h
  change (m*p - tiltSum G S w j)^2 ≤ m*σ*(p*(1-p)) at h
  change m*(p - tiltSum G S w j / m)^2 ≤ _
  apply le_of_mul_le_mul_left _ hm
  rw [← mul_assoc, ← sq, ← mul_pow, mul_sub, mul_div_cancel₀ _ hm.ne']
  exact h.trans_eq (by dsimp only [m,p]; ring)

#print axioms given_interval
#print axioms tilt_covariance
end MIPStar.GapFormal.Signal
