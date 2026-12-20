import Connes.GapFormal.Stage2Variance

/-! costpacked.tex. Tail of a weighted pairwise independent address. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Second
open Connes.Dinur Connes.Dinur.Bridge BridgeJoin Finset
open Signal (Draw)
open Incidence (Pairing Plane Design Label)
open Sampler (Plan)
open Tableau (Role Alice Bob AKey BKey countA countB)
open StagePlay (face Answer)
open Power (Address Site Projection Letters)
open scoped Classical Kronecker
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
local notation "U" => Draw.uniform

variable {D H T : Type} [Fintype D] [Fintype H] [Fintype T] [Nonempty T]
    {p : Draw H} {z : D → H → T} {m : ℝ}

/-- Storage allowance across all positions of one second-stage address (sec:packed). -/
def budget : ℕ := 14300 * 2^30

/-- Indicator that a storage condition fails (sec:packed). -/
def excess (u : Prop) : ℝ := if u then 0 else 1

/-- Chebyshev upper bound in terms of mean cost (sec:packed). -/
def tail (x : ℝ) : ℝ := 63047^2 / (2^30*(14300-x)^2)

/-- Apply the variance bound to overfull addresses (sec:packed). -/
lemma cheb (l : Letters p z) (d : Fintype.card D = 2^30)
    (w : T → ℕ) (e : (U T).E (fun a => (w a : ℝ)) = m)
    (em : m ∈ Set.Ico (0:ℝ) 14300) (c : ∀ t, w t ≤ 63047) :
    p.E (fun u => excess ((∑ i, w (z i u)) ≤ budget)) ≤ tail m := by
  have a : 0 < 14300 - m := sub_pos.mpr em.2
  have k := variance l w e ⟨em.1,em.2.le.trans (by norm_num)⟩ c
  rw [d,Nat.cast_pow,Nat.cast_ofNat] at k
  have b : tail m * ((2:ℝ)^30*(14300-m))^2 = 2^30 * 63047^2 := by
    unfold tail
    field_simp
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((2:ℝ)^30*(14300-m))^2)
  rw [b,← Draw.scale']
  refine le_trans (p.mono fun u => ?_) k
  unfold excess
  split
  · rw [zero_mul]
    exact sq_nonneg _
  next v =>
    rw [one_mul]
    apply pow_le_pow_left₀ (by positivity)
    have hk : (14300:ℝ)*2^30 ≤ ↑(∑ i, w (z i u)) := by
      exact_mod_cast (not_le.mp v).le
    linarith only [hk]

/-- Both storage tails sum to less than 0.000145 (sec:packed). -/
lemma joint_tail : tail (14457564/1024) + tail (3574024/256) < 145/1000000 := by
  norm_num [tail]

#print axioms cheb
#print axioms joint_tail
end MIPStar.GapFormal.ScalePrice.Second
