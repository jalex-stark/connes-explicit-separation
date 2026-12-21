import Connes.Phase3Obstruction.RayProjection
import Connes.Phase3Obstruction.RayBounds
import Connes.Phase3Obstruction.HaloWords

/-! Use the comparisons from LensWords and HaloWords on the longest
tests in Weighted.Tuple. The shorter tests use the lift directly. -/
namespace MIPStar.Connes.Phase3Obstruction.Ray
open Lens AltPort Crown Weighted FiveSharp Matrix ConnesSeven
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
set_option maxHeartbeats 1700000
set_option maxRecDepth 12000

variable {d : ℕ} [NeZero d] {P : CMatrix d} [NeZero P.rank]
  {F : Matrix (Fin d) (Fin P.rank) ℂ} {B : Base d} {U : Six P.rank}
  {α β γ i j r s : ℝ}

theorem power (a : Match P F x y (9/40*r) ((9/40*r)^2)) (p : 0 ≤ r)
    (u : WeightedNear P (r*hsNorm P) (x^19) 1) : Near (17/5*r) (y^19) 1 := by
  rw [show (19:ℕ) = 10+9 by decide,pow_add] at u ⊢
  apply (a.pow 10).join (a.pow 9) p (by positivity) u
  push_cast
  linarith only [sq_nonneg r]

theorem assembled (rot : Match P F B.r U.r α (α^2)) (t : Match P F B.t U.t β (β^2))
    (c : Match P F B.c U.c γ (γ^2)) (a : Match P F B.a U.a i (i^2))
    (b : Match P F B.b U.b j (j^2)) (z : Lift F B.z U.z s)
    (hr : 0 ≤ r) (hs : r ≤ s) (sum : 256*α^2 + β^2 + 80*(γ^2+i^2+j^2) ≤ 4*r^2)
    (g : Good B P (r * hsNorm P)) : U.Inputs (9/2*(17/5*r)) (64*s) ∧ Regular U (17/5*r) := by
  have tests := g.all
  have cube₀ : WeightedNear P (r/25*hsNorm P) (B.r^3) 1 := by
    rw [show r/25*hsNorm P = r*hsNorm P/25 by ring]
    exact g.order
  have rt : 48*α^2 + β^2 ≤ 4*r^2 := by
    linarith only [sum,sq_nonneg α,sq_nonneg γ,sq_nonneg i,sq_nonneg j]
  have lam : γ^2+i^2+j^2 ≤ 1/20*r^2 := by linarith only [sum,sq_nonneg α,sq_nonneg β]
  have hr₀ : α ≤ 1/8*r := le_of_sq_le_sq
    (by linarith only [sum,sq_nonneg β,sq_nonneg γ,sq_nonneg i,sq_nonneg j]) (by positivity)
  have ht₀ : β ≤ 2*r := le_of_sq_le_sq (by linarith only [rt,sq_nonneg α]) (by positivity)
  have hc₀ : γ ≤ 9/40*r := le_of_sq_le_sq
    (by linarith only [lam,sq_nonneg i,sq_nonneg j,sq_nonneg r]) (by positivity)
  have ha₀ : i ≤ 9/40*r := le_of_sq_le_sq
    (by linarith only [lam,sq_nonneg γ,sq_nonneg j,sq_nonneg r]) (by positivity)
  have hb₀ : j ≤ 9/40*r := le_of_sq_le_sq
    (by linarith only [lam,sq_nonneg i,sq_nonneg γ,sq_nonneg r]) (by positivity)
  have h : Coupled B P F U (2*r) s :=
    ⟨a.frame.proj,a.frame.iso,a.frame.range,
      fun q => WeightedNear.mono (tests q) (mul_le_mul_of_nonneg_right
        (by linarith only [hr]) (hsNorm_nonneg _)),
      a.close.mono (by linarith only [ha₀,hr]),b.close.mono (by linarith only [hb₀,hr]),
      c.close.mono (by linarith only [hc₀,hr]),rot.close.mono (by linarith only [hr₀,hr]),
      t.close.mono ht₀,z⟩
  have strong : Regular U (17/5*r) := by
    have u₁ := rot.ad t
    have p₁ := t.ck u₁
    have d1 := rot.close.ad c.close
    have e := rot.close.inv.ad c.close
    constructor
    · exact power (a.relax ha₀) hr (tests 0)
    · exact power (b.relax hb₀) hr (tests 1)
    · exact power (c.relax hc₀) hr (tests 2)
    · exact (lift_pair h.proj h.frame h.range (rot.close.pow 3) (Lift.one _) cube₀).mono (by norm_num; linarith only [hr,hr₀,ht₀,hc₀,ha₀,hb₀])
    · exact (lift_pair h.proj h.frame h.range (rot.close.ck a.close) (Lift.one _) (tests 4)).mono (by linarith only [hr,hr₀,ht₀,hc₀,ha₀,hb₀])
    · exact (lift_pair h.proj h.frame h.range (rot.close.ck b.close) (Lift.one _) (tests 5)).mono (by linarith only [hr,hr₀,ht₀,hc₀,ha₀,hb₀])
    · exact (lift_pair h.proj h.frame h.range (c.close.ck d1) (Lift.one _) (tests 6)).mono (by linarith only [hr,hr₀,ht₀,hc₀,ha₀,hb₀])
    · exact (lift_pair h.proj h.frame h.range ((a.close.ck b.close).ck a.close) (Lift.one _) (tests 7)).mono (by linarith only [hr,hr₀,ht₀,hc₀,ha₀,hb₀])
    · exact (lift_pair h.proj h.frame h.range ((a.close.ck b.close).ck b.close) (Lift.one _) (tests 8)).mono (by linarith only [hr,hr₀,ht₀,hc₀,ha₀,hb₀])
    · exact (lift_pair h.proj h.frame h.range ((c.close.ck a.close).ck a.close) (Lift.one _) (tests 9)).mono (by linarith only [hr,hr₀,ht₀,hc₀,ha₀,hb₀])
    · exact (lift_pair h.proj h.frame h.range ((c.close.ck a.close).ck c.close) (Lift.one _) (tests 10)).mono (by linarith only [hr,hr₀,ht₀,hc₀,ha₀,hb₀])
    · exact (lift_pair h.proj h.frame h.range ((b.close.ck c.close).ck c.close) (Lift.one _) (tests 11)).mono (by linarith only [hr,hr₀,ht₀,hc₀,ha₀,hb₀])
    · exact (lift_pair h.proj h.frame h.range ((b.close.ck c.close).ck b.close) (Lift.one _) (tests 12)).mono (by linarith only [hr,hr₀,ht₀,hc₀,ha₀,hb₀])
    · exact (Halo.central t p₁ hr (by linarith only [hr,hr₀,ht₀,hc₀,ha₀,hb₀]) (by linarith only [rt,sq_nonneg α,sq_nonneg r]) (tests 13)).mono (by linarith only [hr])
    · exact (Halo.central u₁ p₁ hr (by linarith only [hr,hr₀,ht₀,hc₀,ha₀,hb₀]) (by linarith only [rt,sq_nonneg α,sq_nonneg r]) (tests 14)).mono (by linarith only [hr])
    · exact (Halo.nested rot t hr rt (tests 15)).mono (by linarith only [hr])
    · exact (lift_pair h.proj h.frame h.range (t.close.ck a.close) (Lift.one _) (tests 16)).mono (by linarith only [hr,hr₀,ht₀,hc₀,ha₀,hb₀])
    · exact (lift_pair h.proj h.frame h.range (t.close.ck b.close) (Lift.one _) (tests 17)).mono (by linarith only [hr,hr₀,ht₀,hc₀,ha₀,hb₀])
    · exact (lift_pair h.proj h.frame h.range (t.close.ck c.close) (Lift.one _) (tests 18)).mono (by linarith only [hr,hr₀,ht₀,hc₀,ha₀,hb₀])
    · exact (lift_pair h.proj h.frame h.range (t.close.ck e) (Lift.one _) (tests 19)).mono (by linarith only [hr,hr₀,ht₀,hc₀,ha₀,hb₀])
    · exact (lift_pair h.proj h.frame h.range (t.close.ad d1)
        ((c.close.ck a.close).ck (b.close.ck d1)) (tests 20)).mono
        (by linarith only [hr,hr₀,ht₀,hc₀,ha₀,hb₀])

  refine ⟨⟨⟨strong.strong,?_,?_,?_,?_⟩,?_⟩,strong⟩
  · exact h.trivial (h.z.ck h.a) (h.tests 21) (by linarith only [hr,hs])
  · exact h.trivial (h.z.ck h.b) (h.tests 22) (by linarith only [hr,hs])
  · exact h.trivial (h.z.ck h.c) (h.tests 23) (by linarith only [hr,hs])
  · exact h.trivial (h.z.ck h.rot) (h.tests 24) (by linarith only [hr,hs])
  · have l := h.t.ad h.z
    have g := (h.rot.ad h.c).ad l
    exact h.test (g.ck l) (Lift.neg _) (h.tests 25) (by linarith only [hr,hs])

#print axioms assembled
end MIPStar.Connes.Phase3Obstruction.Ray
