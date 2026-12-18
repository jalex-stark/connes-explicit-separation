module

public import Connes.BlockWing.Slot

@[expose] public section
/-! A witness of opposite reported values gives orthogonality on the
left. The rectangular game uses a binary comparison. The synchronous
game supplies the bound on the two slots directly. -/
namespace MIPStar.Connes.BlockWing

open Matrix ThomGame.Analysis Square Trit Clip MIPStar.Connes.Cross Prism
noncomputable section
variable {d k w l : ℕ} {T : Rect d k} {δ η : ℝ}
  {X : Fin l → Obs d} {Y : Fin l → Obs k} {Q : Clip.Bits w k}
  {s : Scheme l w} {f : Plan l w} {i j : Fin l} {p q : K} {y : Fin w}

structure Clash (T : Rect d k) (F G H J : M d) (δ : ℝ) : Prop where
  fj : size (F*(J*T)) ≤ 512*δ
  hg : size (H*(G*T)) ≤ 512*δ
  gh : size (G*(H*T)) ≤ 512*δ
  jf : size (J*(F*T)) ≤ 512*δ

theorem Clash.mono {F G H J : M d} (z : Clash T F G H J δ) (e : δ ≤ η) :
    Clash T F G H J η := by
  have t := mul_le_mul_of_nonneg_left e (show (0:ℝ) ≤ 512 by norm_num)
  exact ⟨z.fj.trans t,z.hg.trans t,z.gh.trans t,z.jf.trans t⟩

def Opposed (f : Plan l w)
    (T : Rect d k) (X : Fin l → Obs d) (δ : ℝ) : Prop :=
  ∀ y i j n, f y = Lens.pair i j 0 0 (n+1) →
    Clash T (seen (X i) 0) (seen (X i) 1) (seen (X j) 0) (seen (X j) 1) δ

theorem Opposed.mono (h : Opposed f T X δ) (e : δ ≤ η) : Opposed f T X η :=
  fun y i j n t => (h y i j n t).mono e

theorem from_rect (v : valid s f = true) (z : Raw T Q X s δ) (n : 0 ≤ δ) :
    Opposed f T X δ := by
  intro y i j a e
  have t := valid.good v y
  rw [e,covers,Bool.and_eq_true,Bool.and_eq_true] at t
  have A := port ((z i).tests _ (of_decide_eq_true t.1.1)) (Clip.proj Q _) (Clip.proj Q _)
  have B := port ((z j).tests _ (of_decide_eq_true t.1.2)) (Clip.proj Q _) (Clip.proj Q _)
  have b := Clip.proj Q (y,0)
  have u : 448*δ ≤ 512*δ := by linarith
  exact ⟨(cross B.swap A.swap n b.one_sub).trans u,
    (cross A.swap B.swap n b.one_sub).trans u,(cross B A n b).trans u,(cross A B n b).trans u⟩

#print axioms from_rect

end
end MIPStar.Connes.BlockWing
