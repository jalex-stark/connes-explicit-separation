import LeanMipstar.Game.Valid
import Connes.Phase3Wing.LaceGuide
import Connes.Phase3Wing.Layer
import Connes.Phase3Wing.WispReader
import Connes.Twine.Tally

/-! Convert the exact number of tested pairs to the common rectangular
amplitude bound. Keep the two unpaired games independent of the older
staged estimates. -/
namespace MIPStar.Connes.Phase3Wing.Lace
open Matrix AltPort Square Trit Clip Crown
noncomputable section
variable {l w r b : ℕ} {s : Scheme l w} {C : ℝ}
set_option maxRecDepth 65536
set_option maxHeartbeats 4500000

theorem sound (hc : 0 < C) (hw : ((rules s).length:ℝ)*C^2 ≤ 2^b)
    (z : ∀ {d k : ℕ} {T : Rect d k} {X : Fin l → Obs d} {Q : Clip.Bits w k} {δ : ℝ},
      Actual s T X Q δ → 0 ≤ δ → size T = 1 → C*δ ≤ tiny r → Phase3Gap.Point.Witness (tiny r))
    (q : ¬ Phase3Gap.Point.Witness (tiny r)) :
    (Clip.game s).qValue ≤ 1 - tiny (2*r+b) := by
  have n := div_nonneg (tiny_pos r).le hc.le
  have a : ((rules s).length:ℝ)*tiny (2*r+b) ≤ (tiny r/C)^2 := by
    rw [div_pow,le_div_iff₀ (by positivity),tiny_pow,Nat.mul_comm r 2,mul_assoc,mul_comm (tiny _),← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hw (tiny_pos _).le).trans (tiny_shift _ _).le
  apply (spec s).played.qValue_le (sub_nonneg.mpr (tiny_one _))
  intro ι κ _ _ _ _ S
  by_contra! h
  obtain ⟨d,k,T,P,Q,ht,e⟩ := rectangle S
  refine q (z (X:=P) (Q:=Q) ?_ n ht (mul_div_cancel₀ _ hc.ne').le)
  intro r v i t h₀
  obtain ⟨b,hb⟩ := Rule.fails (Equiv.refl _) (Equiv.refl _) (rules s) v h₀
  apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) n).mp
  apply (e _ _ i t).le.trans
  apply ((spec s).event S.corr_isProb b hb).trans
  apply le_trans _ a
  refine mul_le_mul ?_ (sub_le_comm.mp h.le)
    (sub_nonneg.mpr ((spec s).played.winProb_le_one S.corr_isProb)) (by positivity)
  exact_mod_cast Rule.mass (Equiv.refl _) (Equiv.refl _) (rules s)

structure Result (g : CGame) (x n w p : ℕ) : Prop where
  valid : g.IsValid
  nX : g.nX = x
  nY : g.nY = 61
  nA : g.nA = 3
  nB : g.nB = 2
  weights : g.weights.length = n
  unit_weights : ∀ v ∈ g.weights, v.2.2 = 1
  wins : g.wins.length = w
  co : g.coValue = 1
  finite : g.qValue ≤ 1 - tiny p
  strict : g.qValue < 1

theorem unit_weights (s : Scheme l w) : ∀ v ∈ (Clip.game s).weights, v.2.2 = 1 := by
  intro v h
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
  rfl

theorem close {s : Scheme l 61} {m n : ℕ}
    (sz : (Clip.game s).weights.length = n ∧ (Clip.game s).wins.length = m)
    (co : (Clip.game s).coValue = 1) (p : (Clip.game s).qValue ≤ 1 - tiny b) :
    Result (Clip.game s) l n m b := by
  refine ⟨?_,rfl,rfl,rfl,rfl,sz.1,unit_weights _,sz.2,co,p,p.trans_lt (sub_lt_self _ (tiny_pos _))⟩
  by_contra bad
  exact zero_ne_one ((CGame.coValue_eq_zero_of_not_isValid bad).symm.trans co)

#print axioms sound
#print axioms close

namespace Short
open Twine.Short
private theorem apart : Twine.Tally.separate scheme = true := by decide
private theorem live : (Clip.rules scheme).all Rule.relevant = true := by decide
private theorem won : ((Clip.rules scheme).map Twine.Tally.counts).sum = 965 := by decide

theorem exact_size : Twine.Short.game.weights.length = 266 ∧ Twine.Short.game.wins.length = 965 := by
  have h := Twine.Tally.tally apart live
  exact ⟨h.1.trans count,h.2.trans won⟩

#print axioms exact_size
end Short

namespace Line
open Taper.Line
private theorem apart : Twine.Tally.separate scheme = true := by decide
private theorem live : (Clip.rules scheme).all Rule.relevant = true := by decide
private theorem won : ((Clip.rules scheme).map Twine.Tally.counts).sum = 954 := by decide

theorem exact_size : Taper.Line.game.weights.length = 263 ∧ Taper.Line.game.wins.length = 954 := by
  have h := Twine.Tally.tally apart live
  exact ⟨h.1.trans count,h.2.trans won⟩

#print axioms exact_size
end Line
end
end MIPStar.Connes.Phase3Wing.Lace
