module

public import Connes.NinePolar
public import Connes.SquareSelector

@[expose] public section
/-! NINE §2. Transport from the origin to every Alice outcome on row one.
Compressing a nontrivial shift back to the origin costs at most 30. -/
namespace MIPStar.Connes.Nine
open Square Win ThomGame.Analysis Matrix Finset
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε : ℝ} (g : Magic T ε)

abbrev start := g.atC 0
abbrev seed := (g.p 0).E 0
abbrev target (a : I) := (g.p 1).P a

theorem stay : seed g * start g = start g := by
  change seed g * (seed g * T) = _
  rw [← Matrix.mul_assoc,((g.p 0).Eproj 0).isIdempotentElem.eq]
  rfl

theorem off (m : J) : Close (30*ε) (seed g * L (g.u 1 m) (start g)) 0 := by
  have e : 0 ≠ move m := by revert m; decide
  have t := (g.shift_corner (move m) 0).lproj ((g.p 0).Eproj 0)
  rw [plus_zero,← Matrix.mul_assoc _ ((g.p 0).E _),Obs.Eorth _ e,Matrix.zero_mul] at t
  simpa only [Magic.F,Obs.shift_move] using t

theorem expand_left (a : I) :
    Close (90*ε) ((4:ℂ) • (seed g * (target g a * start g))) (start g) := by
  have q (m : J) : Close (30*ε)
      (seed g * (Square.pm (ch (gray a) m) • L (g.u 1 m) (start g))) 0 := by
    rw [Matrix.mul_smul]
    simpa only [smul_zero] using (off g m).pm (ch (gray a) m)
  have v := (Close.refl (start g)).add (Close.sum q)
  rw [← Matrix.mul_smul,show target g a = (g.p 1).E (gray a) by rw [Obs.E,gray_gray],
    Obs.expand_apply,Matrix.mul_add,stay,Matrix.mul_sum]
  simp only [Finset.sum_const_zero,add_zero,zero_add,Fintype.card_fin,Nat.cast_ofNat] at v
  exact v.mono (by linarith)

theorem to_alice (a : I) :
    ∃ u : U d, Close (90*ε) (u.val * start g) ((2:ℂ) • (target g a * start g)) := by
  let F := (2:ℂ) • (target g a * seed g)
  have e : F * start g = (2:ℂ) • (target g a * start g) := by
    unfold F
    rw [Matrix.smul_mul,Matrix.mul_assoc,stay]
  have q : Close (90*ε) (Fᴴ*F*start g) (start g) := by
    have h : (seed g)ᴴ = seed g := ((g.p 0).Eproj 0).isSelfAdjoint
    have t : (target g a)ᴴ = target g a := ((g.p 1).proj a).isSelfAdjoint
    have i : target g a * target g a = target g a := ((g.p 1).proj a).isIdempotentElem
    rw [Matrix.mul_assoc,e]
    unfold F
    rw [conjTranspose_smul,conjTranspose_mul,h,t,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,Matrix.mul_assoc,← Matrix.mul_assoc (target g a),i]
    norm_num [map_ofNat]
    exact expand_left g a
  rw [← e]
  exact round_left _ _ q

#print axioms to_alice
end
end MIPStar.Connes.Nine
