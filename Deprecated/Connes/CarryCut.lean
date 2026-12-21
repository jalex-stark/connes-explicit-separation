import Deprecated.Connes.CarryCharge
import Connes.HingeGames
import Deprecated.Connes.PullFit.FourBudget
import Deprecated.Connes.SignWalk.Main
import Deprecated.Connes.RaceMatch.Mixing
import Deprecated.Connes.JointTest.Seed
import Deprecated.Connes.HighStart.Path
import Deprecated.Connes.WireSound
import Deprecated.Connes.FreshGap.Retrieval
import Deprecated.Connes.ClipMeet
import Deprecated.Connes.DuoEncode
import Deprecated.Connes.DuoData
import Deprecated.Connes.Cove57Links
import Deprecated.Connes.WirePerfect
import Deprecated.Connes.Sync.Raw
import Deprecated.Connes.Cove57Perfect
import Deprecated.Connes.WideStripe
import Deprecated.Connes.Sail.Lift
import Deprecated.Connes.Narrow.Program
import Deprecated.Connes.Arch.Program
import Deprecated.Connes.MuxMain
import Deprecated.Connes.Binary.Main

/-! The initial spectral projection can start with two fewer displacement bits.
The first recut runs at 100 and hands four remaining recuts to the schedule at 104. -/
namespace MIPStar.Connes.Carry
open AltPort Crown Weighted FiveSharp Matrix Hinge
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {d k : ℕ} [NeZero d] {B : Base d} {P Q : CMatrix d}

/-- Spend 90 displacement bits and 154 path bits on the same spectral cut. -/
theorem start {D : CMatrix d} (h : Accel.Raw B D (2*tiny 192))
    (hd : IsSelfAdjoint D) (ha : hsNorm D = 1) :
    ∃ P, Schedule B (2^18) P P 45 90 154 69 ∧ 0 < hsNorm P ∧
      disp B.z P ≤ budget 90 (hsNorm P) := by
  let U : Option (Fin 9) → UnitaryMatrix d := fun j => j.elim B.z B.G
  have hu : ∀ i, disp (U i) D ≤ 7*(2*tiny 192) := by
    rintro (_ | i)
    · exact h.z.trans (by linarith only [h.pos])
    · exact h.moveG i
  have hm : (Fintype.card (Option (Fin 9)):ℝ)*(2*(7*(2*tiny 192))) ≤
      tiny (90*2+2) := by norm_num [tiny]
  have hn : Hinge.total B (2^18) 45 (D^2) ≤ tiny (154*2+2) := by
    apply (price h hd).trans
    rw [tiny_pow]
    exact tiny_mul (by decide)
  obtain ⟨P,hp,hpos,hv,hq⟩ := pick (m:=90) (n:=154)
    (show IsHermitian D from hd) ha U hu (Hinge.total B (2^18) 45)
    (fun X => Hinge.positive _ _ _ X) hm hn
  refine ⟨P,⟨hp,?_,Account.of_total hp.nonneg hq,?_⟩,hpos,hv none⟩
  · exact (cost_sup _ _ (fun i => hv (some i))).trans
      (half_le_self (budget_nonneg _ hpos.le))
  · rw [sub_self,hsNorm_zero]
    exact budget_nonneg _ hpos.le

/-- One lower-precision round leaves a deficit of 13, less than 2^4. -/
theorem recuts (h : Schedule B (2^18) P P 45 90 154 69) :
    ∃ Q, Schedule B (2^18) P Q 0 113 149 64 := by
  obtain ⟨R,w⟩ := Schedule.advance (m:=100) (j:=100) (k:=36) (p:=153) (l:=68)
    h rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact Schedule.rounds (m:=104) (k:=4) w rfl (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- The loose input at exponent 15 still has ample room after the weaker initial cut. -/
theorem finish (h : Schedule B (2^18) P Q 0 113 149 64)
    (hp : 0 < hsNorm P) (hz : disp B.z P ≤ budget 90 (hsNorm P)) :
    ∃ n : ℕ, NeZero n ∧ ∃ U : Six n, U.Inputs (tiny 104) (tiny 15) := by
  have ha := hp.le
  have hb := hsNorm_nonneg Q
  have hs : 6*hsNorm P ≤ 8*hsNorm Q := by
    have ht := hs_triangle Q P
    rw [hsNorm_sub_comm Q P] at ht
    have he := h.near.trans (budget_le (n:=2) ha (by decide))
    rw [Weighted.budget, show tiny 2 = 1/4 by norm_num [tiny]] at he
    linarith only [ht,he]
  have hd : hsNorm P ≤ 2*hsNorm Q := by linarith only [hs,hb]
  apply Weighted.project (n:=104) (m:=15) (B:=B) h.proj (by linarith only [hp,hd]) (by decide)
  · intro i
    apply (disp_le_sqrt B.G Q i (k:=6) (by norm_num) (by norm_num)).trans
    exact (mul_le_mul_of_nonneg_left h.energy (by norm_num : (0:ℝ) ≤ 6)).trans
      (six_budget hb hs 104)
  · apply (move_lipschitz B.z P Q).trans
    have he := (mul_le_mul_of_nonneg_left h.near (by norm_num : (0:ℝ) ≤ 2)).trans
      (budget_scale (k:=63) (m:=1) ha (by norm_num) (by decide))
    exact ((add_le_add hz he).trans (budget_sum (k:=22) ha (by decide) (by decide))).trans
      (change_scale hb hd (by decide))
  · intro j
    have ht := h.mass.paid.at_start (budget_nonneg _ ha) h.proj.nonneg
      (sub_nonneg.mp h.proj.one_sub_nonneg)
    exact WeightedNear.mono (ht (.inr (.inr j)))
      ((budget_scale (k:=146) (m:=3) ha (by norm_num) (by decide)).trans
        (change_scale hb hd (by decide)))

/-- The weighted extraction now uses 88 bits above the six-input obstruction. -/
theorem exclude (q : Heat.Denial 104) : ¬ Witness (tiny 192) := by
  rintro ⟨d,k,T,u,v,ht,h,g⟩
  letI := Weighted.rows_ne ht
  obtain ⟨P,h0,hp,hz⟩ := start (Accel.raw_of_weight T u v (tiny_pos _).le h g)
    (weight_self T) (weight_unit T ht)
  obtain ⟨_,h1⟩ := recuts h0
  obtain ⟨_,_,_,l⟩ := finish h1 hp hz
  exact q l

end MIPStar.Connes.Carry
