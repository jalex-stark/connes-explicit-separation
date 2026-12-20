import Connes.GapFormal.ListUnion

/-! Dinur/paper/costpacked.tex. The collision guarantee is simultaneous
over distinct input pairs. The receiver may rename all output letters. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Lists
open Signal Wire Finset Module
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {I : Type} [Fintype I] {K V U : Type} [Field K]
    [AddCommGroup V] [Module K V] [Fintype V]
    [AddCommGroup U] [Module K U] [Fintype U] [DecidableEq U]


/-- Convert the hit count into a uniform fraction at most twice the baseline probability
(sec:packed). -/
lemma rate {T r : ℕ} (ht : 0 < T) (m : Fintype.card I = 2*T*r)
    [Nonempty I] (p : I → Prop) [DecidablePred p] (h : #{i | p i} < 4*r) :
    (Draw.uniform I).E (fun i => if p i then 1 else 0) ≤ 2/(T:ℝ) := by
  simp only [Draw.E,Draw.uniform,← Finset.mul_sum,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [inv_mul_le_iff₀ (by positivity),m,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  refine le_trans (show (↑(#{i | p i}) : ℝ) ≤ 4*r by exact_mod_cast h.le) ?_
  have : 0 < (T:ℝ) := by exact_mod_cast ht
  exact le_of_eq (by field_simp; ring)

variable (K V U I) [Nonempty I]

/-- Choose a short linear list with one collision guarantee for every pair of distinct inputs
(sec:packed). -/
theorem short {r : ℕ} (hr : 0 < r)
    (m : Fintype.card I = 2*Fintype.card U*r) (n : Fintype.card V ≤ 2^r) :
    ∃ v : I → V →ₗ[K] U, HS.Collision (Draw.uniform I) (fun i x => v i x) (2/Fintype.card U) := by
  letI := Fintype.ofInjective (fun f : V →ₗ[K] U => (f : V → U)) DFunLike.coe_injective
  obtain ⟨v,hv⟩ := exists_list I K V U hr m n
  refine ⟨v,fun x y h => rate Fintype.card_pos m (fun i => v i x = v i y) ?_⟩
  simpa only [count,map_sub,sub_eq_zero] using hv (x-y) (sub_ne_zero.mpr h)

/-- Renaming the outputs injectively preserves a collision bound (sec:packed). -/
lemma rename {V J A B : Type} [Fintype J] [DecidableEq A] [DecidableEq B]
    {p : Draw J} {v : J → V → A} {s : ℝ} (h : HS.Collision p v s) {e : A → B}
    (k : Function.Injective e) : HS.Collision p (fun j x => e (v j x)) s := by
  intro x y hxy
  simpa only [k.eq_iff] using h x y hxy

#print axioms rate
#print axioms short
#print axioms rename
end MIPStar.GapFormal.ScalePrice.Lists
