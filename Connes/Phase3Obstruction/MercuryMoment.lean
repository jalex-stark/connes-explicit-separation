import Connes.Phase3Obstruction.MercurySmooth

/-! Repeat ShortWalk.Moment with a one-third Young coefficient
because the full distance charge is now the larger term. -/
namespace MIPStar.Connes.Phase3Obstruction.Mercury
open Matrix Microstate ConnesALT ConnesRound Block AltPort Crown
open scoped Matrix.Norms.L2Operator
noncomputable section
open Inset (stat stat_norm stat_adj)
open ShortWalk (support reach mix projection Tested)
open Orbit (Support transfer midpoint annihilate center)
open WordPush (word)
open Terminal (Profile Regular)
variable {d : ℕ} [NeZero d] {A B : Alg d} {Y : CMatrix d} {δ r m : ℝ}
variable {h : ℕ} [NeZero h] {G : Fin h → UnitaryMatrix d} {p : Profile} {k : ℕ}

def moment (k : ℕ) (p : Profile) (δ r : ℝ) :=
  6*r^2 + (9/8)*(2*δ + (p.distance + tiny k))^2

theorem estimate (b : Regular p G B) (hf : p.factor ≤ 256)
    (hy : matrixOpNorm Y ≤ 1) (hc : E (Block.Z B) Y = 0) (hm : q Y ≤ m)
    (ha : ∀ w : List (Fin h), w.length ≤ reach k →
      Support B Y (m-4*r^2-hsNorm Y*(2*δ)) (act (word G w) Y)) :
    m ≤ moment k p δ r := by
  obtain ⟨z,hz,he,hs⟩ := mix k G (Support B Y _)
    (fun _ _ => midpoint) ha hy
  obtain ⟨z',hz',hd⟩ := projection k b hf hz he
  have l := annihilate (transfer hs hd) hz' hc
  rw [← Crown.hs_sq] at hm
  unfold moment
  linarith only [l,hm,sq_nonneg (hsNorm Y - (3/2)*(2*δ + (p.distance + tiny k)))]

theorem second_moment (b : Regular p G B) (hf : p.factor ≤ 256) (t : Tested k A B G δ r)
    (Q : Resolution B) (hq : ∀ z ∈ Block.Z B, IsSelfAdjoint z → Q.scalar z)
    {F : Frame A} (W : Weights F) (c : Q.I → ℝ)
    (hc : ∀ k, Block.ip (Q.p k) (stat W (c k)) = 0) :
    ∑ k, q (stat W (c k) * Q.p k) ≤ moment k p δ r :=
  estimate b hf (pinch_norm Q _ (fun k => stat_norm W (c k)))
    (center Q hq _ (fun k => stat_adj W (c k)) hc) (pinch_q Q _)
    (support t Q W c)

#print axioms second_moment
end
end MIPStar.Connes.Phase3Obstruction.Mercury
