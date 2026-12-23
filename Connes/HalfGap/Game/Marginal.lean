import Connes.HalfGap.Base
import Connes.HalfGap.Game.Binary
import Connes.HalfGap.Game.Mask
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

/-! The two marginal cost laws and their integer lower bounds. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Binary
open Finset
set_option maxHeartbeats 900000

def batch : ℝ := 31710495171658309171199511/214609248782138744200000000

def line : ℝ := 142171388581381958096230147/214609248782138744200000000

def full : ℝ := 23172043/200000000

def part : ℝ := 14782859/200000000

def A : Weights := fun f => batch*f 84 + line*f 252 + full*f 461 + part*f 720

def Q : Weights := fun f => batch*f 3062 + line*f 1674 + full*f 2420 +
  part/16 * ∑ i ∈ range 16, f (1191+72*i)

lemma ma : A (fun _ => 1) = 1 := by norm_num [A,batch,line,full,part]

lemma mq : Q (fun _ => 1) = 1 := by norm_num [Q,batch,line,full,part]

lemma Lower.single (i d : ℕ) (p : ℝ) (h : (d:ℝ) ≤ S*p) :
    Lower (lump i d) 0 (fun f => p*f i) := by
  refine ⟨_,_,Blocks.single i d,fun f hf => ?_⟩
  simpa only [zero_add,mul_assoc] using mul_le_mul_of_nonneg_right h (hf i)

lemma Lower.add {x y : ℕ} {W V : Weights} (h : Lower x 0 W) (e : Lower y 0 V) :
    Lower (x+y) 0 (fun f => W f + V f) := by
  obtain ⟨_,_,a,b⟩ := h
  obtain ⟨_,_,c,d⟩ := e
  refine ⟨_,_,a.add c,fun f hf => ?_⟩
  simpa only [mul_add] using add_le_add (b f hf) (d f hf)

private def b1 (i : ℕ) :=
  Lower.single i 170354782063703884 batch (by norm_num [batch,S,Nat.shiftLeft_eq])

private def b2 (i : ℕ) :=
  Lower.single i 763771608937915963 line (by norm_num [line,S,Nat.shiftLeft_eq])

private def b3 (i : ℕ) :=
  Lower.single i 133577733401872781 full (by norm_num [full,S,Nat.shiftLeft_eq])

def stages : ℕ → ℕ
  | 0 => 0
  | n+1 => stages n + lump (1191+72*n) 5326086262709646

lemma stages_lower (n : ℕ) :
    Lower (stages n) 0 (fun f => part/16 * ∑ i ∈ range n, f (1191+72*i)) := by
  induction n with
  | zero =>
    refine ⟨_,_,Blocks.empty, ?_⟩
    simp
  | succ n ih =>
    have t := Lower.single (1191+72*n) 5326086262709646 (part/16)
      (by norm_num [part,S,Nat.shiftLeft_eq])
    simp only [stages,sum_range_succ,mul_add]
    exact ih.add t

theorem a_lower : Lower baseA 0 A := by
  exact (((b1 84).add (b2 252)).add (b3 461)).add
    (Lower.single 720 85217380203354346 part (by norm_num [part,S,Nat.shiftLeft_eq]))

theorem q_lower : Lower baseQ 0 Q := by
  rw [show baseQ = lump 3062 170354782063703884 + lump 1674 763771608937915963 +
    lump 2420 133577733401872781 + stages 16 by decide +kernel]
  exact (((b1 3062).add (b2 1674)).add (b3 2420)).add (stages_lower 16)

end MIPStar.GapFormal.HalfGap.Binary
end
