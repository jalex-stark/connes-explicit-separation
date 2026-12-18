module

public import Connes.HingeCycle
public import Connes.HingeAccount

@[expose] public section
/-! HINGE §4. Pass from a positive account to a cycle. The start
at index one supplies both the endpoint and its four translates. -/
namespace MIPStar.Connes.Hinge
open ThomGame.Analysis Crown Weighted
open Accel (score_lamp score_shear turn_other)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {d n m k : ℕ} [NeZero d] {a : ℝ} {B : Base d} {Z : CMatrix d}

theorem Account.cycle (h : Account B n k (budget m a) Z)
    (hn : n = 2^18) (hm : m ≤ 214) (hk : 1 ≤ k) (ha : 0 ≤ a)
    (hp : 0 ≤ Z) (hu : Z ≤ 1) (hx : hsNorm Z ≤ 2*a) :
    Cycle B n (budget m a) Z := by
  have f := h.paid 0 (Nat.zero_le _)
  have g := h.paid 1 hk 1
  rw [pow_zero,Module.End.one_apply] at f
  rw [pow_one] at g
  have v := h.paid.at_track (budget_nonneg _ ha) hp hu
  have b := sound_mid B n
  have w := sound_block B n
  have r : Contract B.shears n (budget m a) Z :=
    contract hn hm B ha hx hp hu (score_shear B) (f 0)
  obtain ⟨t,y⟩ := v (2,Fin.last _)
  refine ⟨budget_nonneg _ ha,
    contract hn hm B ha hx hp hu (score_lamp B) (f 1), r,
    contract hn hm B ha ((b.hs Z).trans hx) (b.pos hp) (b.le_one hu) (score_lamp B) (f 2),
    contract hn hm B ha ((w.hs Z).trans hx) (w.pos hp) (w.le_one hu) (score_lamp B) g,
    ?_,?_,fun i => t (.inr (.inl i)),y⟩
  · intro i
    have z := (sound_act (out B i)).mult w
    have p := h.extra 1 hk i
    unfold probeAt at p
    rw [pow_one] at p
    exact contract hn hm B ha ((z.hs Z).trans hx) (z.pos hp) (z.le_one hu) (score_lamp B) p
  · obtain ⟨u,y⟩ := v (0,Fin.last _)
    have le : 8*budget m a ≤ 17*budget m a := by linarith only [budget_nonneg m ha]
    exact turn_other (B:=B) (fun i => u (.inl i)) y le r.close

#print axioms Account.cycle
end MIPStar.Connes.Hinge
