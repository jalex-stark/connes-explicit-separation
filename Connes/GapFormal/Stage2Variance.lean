import Connes.GapFormal.Stage2Cost

/-! sec:packed. Cost variance using just two marginals. -/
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

omit [Fintype D] in
/-- Distinct centered letter costs have zero cross moment and the diagonal is bounded
(sec:packed). -/
lemma cross (l : Letters p z) {v : T → ℝ} (e : (U T).E v = 0)
    (c : ∀ t, |v t| ≤ 63047) (i j : D) :
    p.E (fun u => v (z i u) * v (z j u)) ≤ if i = j then (63047:ℝ)^2 else 0 := by
  by_cases k : i = j
  · subst j
    rw [if_pos rfl,l.one i (fun a => v a * v a)]
    refine (Draw.mono _ (g := fun _ => (63047:ℝ)^2) ?_).trans_eq (Draw.const ..)
    intro a
    rw [← pow_two,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (c _) _
  rw [if_neg k,l.two i j k (fun a b => v a * v b)]
  simp only [Draw.scale,e,mul_zero,Draw.const,le_refl]

/-- Bound total variance by the number of positions times the squared cost cap (sec:packed). -/
lemma variance (l : Letters p z) (w : T → ℕ) (e : (U T).E (fun a => (w a : ℝ)) = m)
    (em : m ∈ Set.Icc (0:ℝ) 63047) (c : ∀ t, w t ≤ 63047) :
    p.E (fun u => ((↑(∑ i, w (z i u)) : ℝ) - Fintype.card D * m)^2) ≤
      Fintype.card D * (63047:ℝ)^2 := by
  let v (a : T) : ℝ := w a - m
  have h : (U T).E v = 0 := by
    simp only [v,Draw.sub,e,Draw.const,sub_self]
  have b (t : T) : |v t| ≤ 63047 := by
    have cc : (w t : ℝ) ≤ 63047 := by exact_mod_cast c t
    dsimp only [v]
    rw [abs_le]
    constructor <;> linarith [em.1,em.2, Nat.cast_nonneg (α:=ℝ) (w t)]
  have k := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => cross l h b i j
  simp only [sum_ite_eq,mem_univ,if_true,← mul_sum,← sum_mul,← p.sum] at k
  simpa only [v,pow_two,Nat.cast_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] using k

#print axioms variance
end MIPStar.GapFormal.ScalePrice.Second
