module

public import Connes.WideCell

@[expose] public section
/-! DUO §1. Polar preparation of both rows away from the initial measurement. -/
namespace MIPStar.Connes.Wide
open Square ThomGame.Analysis Matrix Finset
open Win (gray)
open Nine (start seed stay round_left)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε : ℝ} (g : Magic T ε)

abbrev target (x : J) (a : I) := (g.p x).P a

theorem off (x : J) (hx : x ≠ 0) (m : J) :
    Close (35*ε) (seed g * L (g.u x m) (start g)) 0 := by
  have t := (cell g x hx m 0).symm.lproj ((g.p 0).Eproj 0)
  rw [Matrix.mul_smul,Magic.F,Obs.shift_move] at t
  have w := (t.trans (Nine.off g m)).pm (phase x m 0)
  rw [smul_smul,pm_sq,one_smul,smul_zero] at w
  exact w.mono (by linarith)

theorem expand_left (x : J) (hx : x ≠ 0) (a : I) :
    Close (105*ε) ((4:ℂ) • (seed g * (target g x a * start g))) (start g) := by
  have q (m : J) : Close (35*ε)
      (seed g * (Square.pm (ch (gray a) m) • L (g.u x m) (start g))) 0 := by
    rw [Matrix.mul_smul]
    simpa only [smul_zero] using (off g x hx m).pm (ch (gray a) m)
  have v := (Close.refl (start g)).add (Close.sum q)
  rw [← Matrix.mul_smul,show target g x a = (g.p x).E (gray a) by rw [Obs.E,gray_gray],
    Obs.expand_apply,Matrix.mul_add,stay,Matrix.mul_sum]
  simp only [Finset.sum_const_zero,add_zero,zero_add,Fintype.card_fin,Nat.cast_ofNat] at v
  exact v.mono (by linarith)

theorem to_alice (x : J) (hx : x ≠ 0) (a : I) :
    ∃ u : U d, Close (105*ε) (u.val * start g) ((2:ℂ) • (target g x a * start g)) := by
  let F := (2:ℂ) • (target g x a * seed g)
  have e : F * start g = (2:ℂ) • (target g x a * start g) := by
    unfold F
    rw [Matrix.smul_mul,Matrix.mul_assoc,stay]
  have q : Close (105*ε) (Fᴴ*F*start g) (start g) := by
    have h : (seed g)ᴴ = seed g := ((g.p 0).Eproj 0).isSelfAdjoint
    have t : (target g x a)ᴴ = target g x a := ((g.p x).proj a).isSelfAdjoint
    have i : target g x a * target g x a = target g x a := ((g.p x).proj a).isIdempotentElem
    rw [Matrix.mul_assoc,e]
    unfold F
    rw [conjTranspose_smul,conjTranspose_mul,h,t,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,Matrix.mul_assoc,← Matrix.mul_assoc (target g x a),i]
    norm_num [map_ofNat]
    exact expand_left g x hx a
  rw [← e]
  exact round_left _ _ q

#print axioms to_alice
end
end MIPStar.Connes.Wide
