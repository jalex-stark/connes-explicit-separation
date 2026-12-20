import Connes.Phase3Obstruction.LumenWords

/-! Reprice RayStrong at the new rotation and lamp weights.
The sum over the two lamp tests in the exceptional word is
estimated before returning to a linear bound. -/
namespace MIPStar.Connes.Phase3Obstruction.Lumen
open Sundial (Refined)
open Ray (Regular)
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
    (hr : 0 ≤ r) (hs : r ≤ s) (sum : 108*α^2 + β^2 + 232/5*(γ^2+i^2+j^2) ≤ 4*r^2)
    (g : Passed P (r/100 * hsNorm P) (targetTest B)) : U.Inputs (9/2*(16/5*r)) (64*s) ∧ Refined U (16/5*r) := by
  have tests := g
  have rt : 108*α^2 + β^2 ≤ 4*r^2 := by
    linarith only [sum,sq_nonneg α,sq_nonneg γ,sq_nonneg i,sq_nonneg j]
  have lam : γ^2+i^2+j^2 ≤ 5/58*r^2 := by linarith only [sum,sq_nonneg α,sq_nonneg β]
  have hr₀ : α ≤ 39/200*r := le_of_sq_le_sq
    (by linarith only [sum,sq_nonneg β,sq_nonneg γ,sq_nonneg i,sq_nonneg j,sq_nonneg r]) (by positivity)
  have ht₀ : β ≤ 2*r := le_of_sq_le_sq (by linarith only [rt,sq_nonneg α]) (by positivity)
  have hc₀ : γ ≤ 3/10*r := le_of_sq_le_sq
    (by linarith only [lam,sq_nonneg i,sq_nonneg j,sq_nonneg r]) (by positivity)
  have ha₀ : i ≤ 3/10*r := le_of_sq_le_sq
    (by linarith only [lam,sq_nonneg γ,sq_nonneg j,sq_nonneg r]) (by positivity)
  have hb₀ : j ≤ 3/10*r := le_of_sq_le_sq
    (by linarith only [lam,sq_nonneg i,sq_nonneg γ,sq_nonneg r]) (by positivity)
  have v : 9*γ+4*i+4*j ≤ 16/5*r := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [lam,sq_nonneg (4*γ-9*i),sq_nonneg (4*γ-9*j),sq_nonneg (4*i-4*j),sq_nonneg r]
  have h : Coupled B P F U (2*r) s :=
    ⟨a.frame.proj,a.frame.iso,a.frame.range,
      fun q => WeightedNear.mono (tests q) (mul_le_mul_of_nonneg_right
        (by linarith only [hr]) (hsNorm_nonneg _)),
      a.close.mono (by linarith only [ha₀,hr]),b.close.mono (by linarith only [hb₀,hr]),
      c.close.mono (by linarith only [hc₀,hr]),rot.close.mono (by linarith only [hr₀,hr]),
      t.close.mono ht₀,z⟩
  have strong : Regular U (16/5*r) := by
    have u₁ := rot.ad t
    have p₁ := t.ck u₁
    have d1 := rot.close.ad c.close
    have e := rot.close.inv.ad c.close
    constructor
    · exact power (a.relax ha₀) hr (tests 0)
    · exact power (b.relax hb₀) hr (tests 1)
    · exact power (c.relax hc₀) hr (tests 2)
    · exact cycle (rot.relax hr₀) hr (tests 3)
    · exact (lift_pair h.proj h.frame h.range (rot.close.ck a.close) (Lift.one _) (tests 4)).mono (by linarith only [hr,hr₀,ht₀,hc₀,ha₀,hb₀])
    · exact (lift_pair h.proj h.frame h.range (rot.close.ck b.close) (Lift.one _) (tests 5)).mono (by linarith only [hr,hr₀,ht₀,hc₀,ha₀,hb₀])
    · exact (lift_pair h.proj h.frame h.range (c.close.ck d1) (Lift.one _) (tests 6)).mono (by linarith only [hr,hr₀,ht₀,hc₀,ha₀,hb₀])
    · exact (lift_pair h.proj h.frame h.range ((a.close.ck b.close).ck a.close) (Lift.one _) (tests 7)).mono (by linarith only [hr,hr₀,ht₀,hc₀,ha₀,hb₀])
    · exact (lift_pair h.proj h.frame h.range ((a.close.ck b.close).ck b.close) (Lift.one _) (tests 8)).mono (by linarith only [hr,hr₀,ht₀,hc₀,ha₀,hb₀])
    · exact (lift_pair h.proj h.frame h.range ((c.close.ck a.close).ck a.close) (Lift.one _) (tests 9)).mono (by linarith only [hr,hr₀,ht₀,hc₀,ha₀,hb₀])
    · exact (lift_pair h.proj h.frame h.range ((c.close.ck a.close).ck c.close) (Lift.one _) (tests 10)).mono (by linarith only [hr,hr₀,ht₀,hc₀,ha₀,hb₀])
    · exact (lift_pair h.proj h.frame h.range ((b.close.ck c.close).ck c.close) (Lift.one _) (tests 11)).mono (by linarith only [hr,hr₀,ht₀,hc₀,ha₀,hb₀])
    · exact (lift_pair h.proj h.frame h.range ((b.close.ck c.close).ck b.close) (Lift.one _) (tests 12)).mono (by linarith only [hr,hr₀,ht₀,hc₀,ha₀,hb₀])
    · exact (central t p₁ hr (by linarith only [hr,hr₀,ht₀,hc₀,ha₀,hb₀]) (by linarith only [rt,sq_nonneg α,sq_nonneg r]) (tests 13)).mono (by linarith only [hr])
    · exact (central u₁ p₁ hr (by linarith only [hr,hr₀,ht₀,hc₀,ha₀,hb₀]) (by linarith only [rt,sq_nonneg α,sq_nonneg r]) (tests 14)).mono (by linarith only [hr])
    · exact (nested rot t hr rt (tests 15)).mono (by linarith only [hr])
    · exact (lift_pair h.proj h.frame h.range (t.close.ck a.close) (Lift.one _) (tests 16)).mono (by linarith only [hr,hr₀,ht₀,hc₀,ha₀,hb₀])
    · exact (lift_pair h.proj h.frame h.range (t.close.ck b.close) (Lift.one _) (tests 17)).mono (by linarith only [hr,hr₀,ht₀,hc₀,ha₀,hb₀])
    · exact (lift_pair h.proj h.frame h.range (t.close.ck c.close) (Lift.one _) (tests 18)).mono (by linarith only [hr,hr₀,ht₀,hc₀,ha₀,hb₀])
    · exact (lift_pair h.proj h.frame h.range (t.close.ck e) (Lift.one _) (tests 19)).mono (by linarith only [hr,hr₀,ht₀,hc₀,ha₀,hb₀])
    · exact (lift_pair h.proj h.frame h.range (t.close.ad d1)
        ((c.close.ck a.close).ck (b.close.ck d1)) (tests 20)).mono
        (by linarith only [hr,hr₀,ht₀,v])


  have pair {u v : ℝ} (p : u^2+v^2 ≤ 5/58*r^2) :
      (2*(u+v)+u)^2 ≤ 113/100*r^2 ∧ 2*(u^2+v^2)+u^2 ≤ 26/100*r^2 := by
    constructor <;> linarith only [p,sq_nonneg (2*u-3*v),sq_nonneg v,sq_nonneg r]
  have xy := pair (u:=i) (v:=j) (by linarith only [lam,sq_nonneg γ])
  have yx := pair (u:=j) (v:=i) (by linarith only [lam,sq_nonneg γ])
  have zx := pair (u:=γ) (v:=i) (by linarith only [lam,sq_nonneg j])
  have xz := pair (u:=i) (v:=γ) (by linarith only [lam,sq_nonneg j])
  have yz := pair (u:=j) (v:=γ) (by linarith only [lam,sq_nonneg i])
  have zy := pair (u:=γ) (v:=j) (by linarith only [lam,sq_nonneg i])
  refine ⟨⟨⟨strong.strong,?_,?_,?_,?_⟩,?_⟩,strong,?_,?_,?_,?_,?_,?_⟩
  · exact h.trivial (h.z.ck h.a) (h.tests 21) (by linarith only [hr,hs])
  · exact h.trivial (h.z.ck h.b) (h.tests 22) (by linarith only [hr,hs])
  · exact h.trivial (h.z.ck h.c) (h.tests 23) (by linarith only [hr,hs])
  · exact h.trivial (h.z.ck h.rot) (h.tests 24) (by linarith only [hr,hs])
  · have l := h.t.ad h.z
    have g := (h.rot.ad h.c).ad l
    exact h.test (g.ck l) (Lift.neg _) (h.tests 25) (by linarith only [hr,hs])

  · exact commutator (a.ck b) a hr (by linarith only [xy.1]) (by linarith only [xy.2]) (tests 7)
  · exact commutator (a.ck b) b hr (by linarith only [yx.1]) (by linarith only [yx.2]) (tests 8)
  · exact commutator (c.ck a) a hr (by linarith only [xz.1]) (by linarith only [xz.2]) (tests 9)
  · exact commutator (c.ck a) c hr (by linarith only [zx.1]) (by linarith only [zx.2]) (tests 10)
  · exact commutator (b.ck c) c hr (by linarith only [zy.1]) (by linarith only [zy.2]) (tests 11)
  · exact commutator (b.ck c) b hr (by linarith only [yz.1]) (by linarith only [yz.2]) (tests 12)

#print axioms assembled
end MIPStar.Connes.Phase3Obstruction.Lumen
