module

public import Connes.ShortWalk.Mix

@[expose] public section
/-! The affine moment argument of Inset with a variable projection
tolerance and a matching finite radius of the inverse-word orbit. -/
namespace MIPStar.Connes.ShortWalk
open Inset (stat stat_norm stat_adj exact_gradient)
open Matrix Microstate ConnesALT ConnesRound Block ThomGame.Analysis Crown
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ} [NeZero d] {A B : Alg d} {Y Z Z' : CMatrix d}
  {v w : UnitaryMatrix d} {δ r m : ℝ}

open WordPush (word)
open Terminal (Profile Regular)
variable {h : ℕ} [NeZero h] {G : Fin h → UnitaryMatrix d} {p : Profile}

open Orbit (Support transfer midpoint annihilate center)

variable {k : ℕ}

def Tested (k : ℕ) (A B : Alg d) (G : Fin h → UnitaryMatrix d) (δ r : ℝ) : Prop :=
  ∀ w : List (Fin h), w.length ≤ reach k →
    ∃ v : UnitaryMatrix d, (∀ z ∈ B, v.val * z = z * v.val) ∧
      Crown.Near δ (word G w) v ∧ Direct.Signed A B v r

omit [NeZero h] in
theorem support (t : Tested k A B G δ r)
    (Q : Resolution B) {F : Frame A} (W : Weights F) (c : Q.I → ℝ) :
    let x := fun k => stat W (c k)
    let y := pinch Q x
    let m := ∑ k, q (x k * Q.p k)
    ∀ w : List (Fin h), w.length ≤ reach k →
      Support B y (m-4*r^2-hsNorm y*(2*δ)) (act (word G w) y) := by
  intro x y m w hw
  obtain ⟨v,hv,hn,hs⟩ := t w hw
  have hy : matrixOpNorm y ≤ 1 := pinch_norm Q x (fun _ => stat_norm _ _)
  apply transfer (Z:=act v y) _ (hn.symm.action hy)
  intro b hb
  have l : m ≤ 4*r^2 + Block.ip y (act b (act v y)) := exact_gradient Q W c hv hs hb
  linarith only [l]

def moment (k : ℕ) (p : Profile) (δ r : ℝ) :=
  5*r^2 + (25/16)*(2*δ + (p.distance + tiny k))^2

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
  linarith only [l,hm,sq_nonneg (hsNorm Y - (5/2)*(2*δ + (p.distance + tiny k)))]

theorem second_moment (b : Regular p G B) (hf : p.factor ≤ 256) (t : Tested k A B G δ r)
    (Q : Resolution B) (hq : ∀ z ∈ Block.Z B, IsSelfAdjoint z → Q.scalar z)
    {F : Frame A} (W : Weights F) (c : Q.I → ℝ)
    (hc : ∀ k, Block.ip (Q.p k) (stat W (c k)) = 0) :
    ∑ k, q (stat W (c k) * Q.p k) ≤ moment k p δ r :=
  estimate b hf (pinch_norm Q _ (fun k => stat_norm W (c k)))
    (center Q hq _ (fun k => stat_adj W (c k)) hc) (pinch_q Q _)
    (support t Q W c)

end
end MIPStar.Connes.ShortWalk
