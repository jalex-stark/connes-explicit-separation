import Deprecated.Connes.Phase3Obstruction.HaloWords

/-! Use the comparisons from LensWords and HaloWords on the longest
tests in Weighted.Tuple. The shorter tests use the lift directly. -/
namespace MIPStar.Connes.Phase3Obstruction.Halo
open Lens AltPort Crown Weighted FiveSharp Matrix ConnesSeven
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
set_option maxHeartbeats 1700000
set_option maxRecDepth 12000

variable {d : ℕ} [NeZero d] {P : CMatrix d} [NeZero P.rank]
  {F : Matrix (Fin d) (Fin P.rank) ℂ} {B : Base d} {U : Six P.rank}
  {α β γ i j r s : ℝ}

theorem assembled (rot : Match P F B.r U.r α (α^2)) (t : Match P F B.t U.t β (β^2))
    (c : Match P F B.c U.c γ (γ^2)) (a : Match P F B.a U.a i (i^2))
    (b : Match P F B.b U.b j (j^2)) (z : Lift F B.z U.z s)
    (hr : 0 ≤ r) (hs : r ≤ s) (rt : 48*α^2 + β^2 ≤ 4*r^2) (lam : γ^2 + i^2 + j^2 ≤ 5/4*r^2)
    (tests : Passed P (r * hsNorm P) (targetTest B)) : U.Inputs (76/5*r) (64*s) := by
  have hr₀ : α ≤ 3/10*r := le_of_sq_le_sq
    (by linarith only [rt,sq_nonneg β,sq_nonneg r]) (by positivity)
  have ht₀ : β ≤ 2*r := le_of_sq_le_sq (by linarith only [rt,sq_nonneg α]) (by positivity)
  have hc₀ : γ ≤ 9/8*r := le_of_sq_le_sq
    (by linarith only [lam,sq_nonneg i,sq_nonneg j,sq_nonneg r]) (by positivity)
  have ha₀ : i ≤ 9/8*r := le_of_sq_le_sq
    (by linarith only [lam,sq_nonneg γ,sq_nonneg j,sq_nonneg r]) (by positivity)
  have hb₀ : j ≤ 9/8*r := le_of_sq_le_sq
    (by linarith only [lam,sq_nonneg i,sq_nonneg γ,sq_nonneg r]) (by positivity)
  have h : Coupled B P F U (2*r) s :=
    ⟨a.frame.proj,a.frame.iso,a.frame.range,
      fun q => WeightedNear.mono (tests q) (mul_le_mul_of_nonneg_right
        (by linarith only [hr]) (hsNorm_nonneg _)),
      a.close.mono (by linarith only [ha₀,hr]),b.close.mono (by linarith only [hb₀,hr]),
      c.close.mono (by linarith only [hc₀,hr]),rot.close.mono (by linarith only [hr₀,hr]),
      t.close.mono ht₀,z⟩
  have strong : U.Strong (76/5*r) := by
    have u₁ := rot.ad t
    have p₁ := t.ck u₁
    have d1 := rot.close.ad c.close
    have e := rot.close.inv.ad c.close
    constructor
    · exact power (a.relax ha₀) hr (tests 0)
    · exact power (b.relax hb₀) hr (tests 1)
    · exact power (c.relax hc₀) hr (tests 2)
    · exact h.trivial (rot.close.pow 3) (h.tests 3) (by norm_num; linarith only [hr,hr₀,ht₀,hc₀,ha₀,hb₀])
    · exact h.trivial (rot.close.ck a.close) (h.tests 4) (by linarith only [hr,hr₀,ht₀,hc₀,ha₀,hb₀])
    · exact h.trivial (rot.close.ck b.close) (h.tests 5) (by linarith only [hr,hr₀,ht₀,hc₀,ha₀,hb₀])
    · exact h.trivial (c.close.ck d1) (h.tests 6) (by linarith only [hr,hr₀,ht₀,hc₀,ha₀,hb₀])
    · exact h.trivial ((a.close.ck b.close).ck a.close) (h.tests 7) (by linarith only [hr,hr₀,ht₀,hc₀,ha₀,hb₀])
    · exact h.trivial ((a.close.ck b.close).ck b.close) (h.tests 8) (by linarith only [hr,hr₀,ht₀,hc₀,ha₀,hb₀])
    · exact h.trivial ((c.close.ck a.close).ck a.close) (h.tests 9) (by linarith only [hr,hr₀,ht₀,hc₀,ha₀,hb₀])
    · exact h.trivial ((c.close.ck a.close).ck c.close) (h.tests 10) (by linarith only [hr,hr₀,ht₀,hc₀,ha₀,hb₀])
    · exact h.trivial ((b.close.ck c.close).ck c.close) (h.tests 11) (by linarith only [hr,hr₀,ht₀,hc₀,ha₀,hb₀])
    · exact h.trivial ((b.close.ck c.close).ck b.close) (h.tests 12) (by linarith only [hr,hr₀,ht₀,hc₀,ha₀,hb₀])
    · exact central t p₁ hr (by linarith only [hr,hr₀,ht₀,hc₀,ha₀,hb₀]) (by linarith only [rt,sq_nonneg α,sq_nonneg r]) (tests 13)
    · exact central u₁ p₁ hr (by linarith only [hr,hr₀,ht₀,hc₀,ha₀,hb₀]) (by linarith only [rt,sq_nonneg α,sq_nonneg r]) (tests 14)
    · exact nested rot t hr rt (tests 15)
    · exact h.trivial (t.close.ck a.close) (h.tests 16) (by linarith only [hr,hr₀,ht₀,hc₀,ha₀,hb₀])
    · exact h.trivial (t.close.ck b.close) (h.tests 17) (by linarith only [hr,hr₀,ht₀,hc₀,ha₀,hb₀])
    · exact h.trivial (t.close.ck c.close) (h.tests 18) (by linarith only [hr,hr₀,ht₀,hc₀,ha₀,hb₀])
    · exact h.trivial (t.close.ck e) (h.tests 19) (by linarith only [hr,hr₀,ht₀,hc₀,ha₀,hb₀])
    · exact exceptional rot t c a b hr rt lam (tests 20)

  refine ⟨⟨strong,?_,?_,?_,?_⟩,?_⟩
  · exact h.trivial (h.z.ck h.a) (h.tests 21) (by linarith only [hr,hs])
  · exact h.trivial (h.z.ck h.b) (h.tests 22) (by linarith only [hr,hs])
  · exact h.trivial (h.z.ck h.c) (h.tests 23) (by linarith only [hr,hs])
  · exact h.trivial (h.z.ck h.rot) (h.tests 24) (by linarith only [hr,hs])
  · have l := h.t.ad h.z
    have g := (h.rot.ad h.c).ad l
    exact h.test (g.ck l) (Lift.neg _) (h.tests 25) (by linarith only [hr,hs])

#print axioms assembled
end MIPStar.Connes.Phase3Obstruction.Halo
