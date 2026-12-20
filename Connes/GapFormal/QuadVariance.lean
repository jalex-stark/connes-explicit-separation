import Connes.GapFormal.QuadBound

/-! costpower.tex eq:quadratic. Number of inspected failures for pairwise uniform graphs. -/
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
variable (h : Letters p z) (f : T → F → ℝ)

include h

/-- Compute the mean number of inspected marks from uniform marginals (eq:quadratic). -/
lemma first : p.E (fun i => ∑ t, f t (z t i)) = ∑ t, (UF).E (f t) := by
  rw [Draw.sum]
  exact sum_congr rfl fun t _ => h.one t _

omit [Fintype T] in
/-- Separate diagonal and distinct positions in a pairwise independent word (eq:quadratic). -/
lemma second (t u : T) (hf : ∀ t a, f t a ∈ Set.Icc (0:ℝ) 1) :
    p.E (fun i => f t (z t i)*f u (z u i)) ≤
    (UF).E (f t)*(UF).E (f u) + if t = u then (UF).E (f t) else 0 := by
  by_cases e : t = u
  · subst u
    rw [if_pos rfl]
    refine le_add_of_nonneg_of_le (mul_self_nonneg _) ?_
    refine (p.mono (g := fun i => f t (z t i)) ?_).trans_eq (h.one t (f t))
    exact fun i => mul_le_of_le_one_right (hf _ _).1 (hf _ _).2
  rw [if_neg e,add_zero,h.two t u e (fun a b => f t a*f u b)]
  simp only [Draw.scale,Draw.scale',le_refl]

/-- Bound the second moment of the sum of inspection indicators (eq:quadratic). -/
theorem rawMoment (hf : ∀ t a, f t a ∈ Set.Icc (0:ℝ) 1) :
    p.E (fun i => (∑ t, f t (z t i))^2) ≤
      (∑ t, (UF).E (f t))^2 + ∑ t, (UF).E (f t) := by
  have k := sum_le_sum (s := univ) fun t _ =>
    sum_le_sum (s := univ) fun u _ => h.second f t u hf
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,if_true,← Finset.mul_sum,
    ← Finset.sum_mul,← p.sum] at k
  simpa only [pow_two] using k

#print axioms first
#print axioms rawMoment
end Letters
end MIPStar.GapFormal.Power
