import Connes.GapFormal.QuadZero

/-! costpower.tex eq:quadratic. Uniform inspection of the graph of a pairwise-independent word. -/
noncomputable section
namespace MIPStar.GapFormal.Power
open Signal ScalePrice.Channel Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096


variable {H T F : Type} [Fintype H] [Fintype T] [Fintype F] [Nonempty F]
  {p : Draw H} {z : T → H → F}
local notation "UF" => Draw.uniform F


namespace Letters
variable {O : Type} [Fintype O] (h : Letters p z) (b : T × F → Bool)

/-- Express the total number of misses in terms of the expected inspected count (eq:quadratic). -/
theorem total_miss :
    (∑ i : T × F, miss b i.1 i.2) = (Fintype.card F:ℝ)*meanMiss b := by
  have n : (Fintype.card F : ℝ) ≠ 0 := by positivity
  simp only [Fintype.sum_prod_type,meanMiss,Draw.E,Draw.uniform,← Finset.mul_sum,
    mul_inv_cancel_left₀ n]

/-- Every injective list of outside sites contains at most all misses (eq:quadratic). -/
lemma count_le (u : O → T × F) (e : Function.Injective u) :
    count u b ≤ (Fintype.card F:ℝ)*meanMiss b := by
  rw [← total_miss]
  let f := fun i : T × F => miss b i.1 i.2
  have g (i) : 0 ≤ f i := by unfold f miss; split <;> norm_num
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (subset_univ (univ.image u)) (fun i _ _ => g i))
  rw [sum_image e.injOn]
  rfl

/-- Graph directions suffice, with c exactly the alphabet size. No regularity assumption on the
failure set is used (eq:quadratic). -/
def screen (h : Letters p z) (u : H → O → T × F) (e : ∀ i, Function.Injective (u i)) :
    Screen H (T × F) T O (Fintype.card F) where
  μ := p
  see i t := (t,z t i)
  rest := u
  bound b := by
    let s := fun i t => (t,z t i)
    have k := h.no_fail s b (fun _ _ => rfl)
    have a (i) : 0 ≤ hit (s i) b := by unfold hit; split <;> norm_num
    have m := p.mono fun i => mul_le_mul_of_nonneg_left (count_le b (u i) (e i)) (a i)
    rw [p.scale'] at m
    refine m.trans ?_
    rw [mul_comm,mul_assoc]
    exact mul_le_mul_of_nonneg_left k (by positivity)

#print axioms total_miss
#print axioms screen
end Letters
end MIPStar.GapFormal.Power
