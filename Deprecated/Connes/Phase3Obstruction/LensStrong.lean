import Deprecated.Connes.Phase3Obstruction.LensLong

/-! Use the comparisons from LensWords and LensLong on the longest
tests in Weighted.Tuple. The shorter tests use the lift directly. -/
namespace MIPStar.Connes.Phase3Obstruction.Lens
open AltPort Crown Weighted FiveSharp Matrix ConnesSeven
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
set_option maxHeartbeats 1700000
set_option maxRecDepth 12000

variable {d : ℕ} [NeZero d] {P : CMatrix d} [NeZero P.rank]
  {F : Matrix (Fin d) (Fin P.rank) ℂ} {B : Base d} {U : Six P.rank}
  {α β γ i j r s : ℝ}

theorem assembled (rot : Match P F B.r U.r α (α^2)) (t : Match P F B.t U.t β (β^2))
    (c : Match P F B.c U.c γ (γ^2)) (a : Match P F B.a U.a i (i^2))
    (b : Match P F B.b U.b j (j^2)) (z : Lift F B.z U.z s)
    (hr : 0 ≤ r) (hs : r ≤ s) (sum : α^2 + β^2 + γ^2 + i^2 + j^2 ≤ r^2)
    (tests : Passed P (r/100 * hsNorm P) (targetTest B)) : U.Inputs (12*r) (64*s) := by
  have hr₀ : α ≤ r := le_of_sq_le_sq
    (by linarith only [sum,sq_nonneg β,sq_nonneg γ,sq_nonneg i,sq_nonneg j]) hr
  have ht₀ : β ≤ r := le_of_sq_le_sq
    (by linarith only [sum,sq_nonneg α,sq_nonneg γ,sq_nonneg i,sq_nonneg j]) hr
  have hc₀ : γ ≤ r := le_of_sq_le_sq
    (by linarith only [sum,sq_nonneg α,sq_nonneg β,sq_nonneg i,sq_nonneg j]) hr
  have ha₀ : i ≤ r := le_of_sq_le_sq
    (by linarith only [sum,sq_nonneg α,sq_nonneg β,sq_nonneg γ,sq_nonneg j]) hr
  have hb₀ : j ≤ r := le_of_sq_le_sq
    (by linarith only [sum,sq_nonneg α,sq_nonneg β,sq_nonneg γ,sq_nonneg i]) hr
  have h : Coupled B P F U r s :=
    ⟨a.frame.proj,a.frame.iso,a.frame.range,
      fun q => WeightedNear.mono (tests q) (mul_le_mul_of_nonneg_right
        (by linarith only [hr]) (hsNorm_nonneg _)),
      a.close.mono ha₀,b.close.mono hb₀,c.close.mono hc₀,rot.close.mono hr₀,t.close.mono ht₀,z⟩
  have strong : U.Strong (12*r) := by
    have u₁ := (rot.relax hr₀).ad (t.relax ht₀)
    have p₁ := (t.relax ht₀).ck u₁
    have d1 := h.rot.ad h.c
    have e := h.rot.inv.ad h.c
    constructor
    · exact (a.relax ha₀).power (tests 0)
    · exact (b.relax hb₀).power (tests 1)
    · exact (c.relax hc₀).power (tests 2)
    · exact h.trivial (h.rot.pow 3) (h.tests 3) (by norm_num; linarith only [hr])
    · exact h.trivial (h.rot.ck h.a) (h.tests 4) (by linarith only [hr])
    · exact h.trivial (h.rot.ck h.b) (h.tests 5) (by linarith only [hr])
    · exact h.trivial (h.c.ck d1) (h.tests 6) (by linarith only [hr])
    · exact h.trivial ((h.a.ck h.b).ck h.a) (h.tests 7) (by linarith only [hr])
    · exact h.trivial ((h.a.ck h.b).ck h.b) (h.tests 8) (by linarith only [hr])
    · exact h.trivial ((h.c.ck h.a).ck h.a) (h.tests 9) (by linarith only [hr])
    · exact h.trivial ((h.c.ck h.a).ck h.c) (h.tests 10) (by linarith only [hr])
    · exact h.trivial ((h.b.ck h.c).ck h.c) (h.tests 11) (by linarith only [hr])
    · exact h.trivial ((h.b.ck h.c).ck h.b) (h.tests 12) (by linarith only [hr])
    · exact (t.relax ht₀).central p₁ hr (by linarith only [hr]) (by linarith only [sq_nonneg r]) (tests 13)
    · exact u₁.central p₁ hr (by linarith only [hr]) (by linarith only [sq_nonneg r]) (tests 14)
    · exact nested rot t hr (by linarith only [sum,sq_nonneg i,sq_nonneg j,sq_nonneg γ]) (tests 15)
    · exact h.trivial (h.t.ck h.a) (h.tests 16) (by linarith only [hr])
    · exact h.trivial (h.t.ck h.b) (h.tests 17) (by linarith only [hr])
    · exact h.trivial (h.t.ck h.c) (h.tests 18) (by linarith only [hr])
    · exact h.trivial (h.t.ck e) (h.tests 19) (by linarith only [hr])
    · exact exceptional rot t c a b hr sum (tests 20)

  refine ⟨⟨strong,?_,?_,?_,?_⟩,?_⟩
  · exact h.trivial (h.z.ck h.a) (h.tests 21) (by linarith only [hr,hs])
  · exact h.trivial (h.z.ck h.b) (h.tests 22) (by linarith only [hr,hs])
  · exact h.trivial (h.z.ck h.c) (h.tests 23) (by linarith only [hr,hs])
  · exact h.trivial (h.z.ck h.rot) (h.tests 24) (by linarith only [hr,hs])
  · have l := h.t.ad h.z
    have g := (h.rot.ad h.c).ad l
    exact h.test (g.ck l) (Lift.neg _) (h.tests 25) (by linarith only [hr,hs])

#print axioms assembled
end MIPStar.Connes.Phase3Obstruction.Lens
