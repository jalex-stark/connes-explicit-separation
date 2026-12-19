import Connes.Phase3Small.Corners

/-! Preparing the two local polar moves. The estimates charge a half
unit for each coarse sign selector and five units for each corner shift. -/
namespace MIPStar.Connes.Phase3Small
open Square Matrix AltPort
open Win (sign colsign gray)
open Wide (lo hi jump backjump ne locate band holds band_sum phase sign_rule)
open Nine (round_left round_right times factor modulus)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε : ℝ} (g : Snap T ε)

namespace Snap
variable {i j : I}
def W (i j : I) := (g.q (sep i j)).pick (chosenB i j)

theorem Wproj (i j : I) : IsStarProjection (g.W i j) := Obs.pick_proj _ _

theorem selector (i j : I) :
    Square.Close (ε/2) ((g.p 0).pick (chosen i j) * T) (T * g.W i j) :=
  g.link 0 (sep i j) (ch i (sep i j))

theorem W_keep (i j : I) : Square.Close (ε/2) (g.atC i) (g.atC i * g.W i j) := by
  have a := (g.selector i j).lproj ((g.p 0).Eproj i)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,Obs.E, Obs.pick, Obs.at_left,chosen_yes] at a
  simpa only [bit,if_true,one_smul] using a

theorem W_drop (h : i ≠ j) : Square.Close (ε/2) 0 (g.atC j * g.W i j) := by
  have a := (g.selector i j).lproj ((g.p 0).Eproj j)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,Obs.E, Obs.pick, Obs.at_left,chosen_no i j h] at a
  simpa only [bit,Bool.false_eq_true,if_false,zero_smul,Matrix.zero_mul] using a

end Snap

namespace Shift
abbrev start := g.atC 0
abbrev seed := (g.p 0).E 0
theorem stay : seed g * start g = start g := by
  change seed g * (seed g * T) = _
  rw [← Matrix.mul_assoc,((g.p 0).Eproj 0).isIdempotentElem.eq]
  rfl

abbrev cell (j : J) (b : I) := (g.q j).P b

theorem middle (j : J) : g.B (move j) = (g.q j).row 1 := by
  rw [g.B_move]
  exact Obs.col_middle _ _

end Shift

namespace Flow
open Shift (start seed stay cell middle)

theorem factor_small : ‖factor‖ ≤ 283/200 := by
  have h := congrArg norm modulus
  rw [norm_mul,norm_star,Complex.norm_ofNat] at h
  nlinarith

theorem pair_band (j : J) (b : I) :
    Square.Close (ε/2) (g.atC (lo j b) + g.atC (hi j b)) (T * band (g.q j) b) := by
  have h := g.link 0 j (sign b 0)
  have a : (fun a => decide (sign a j = sign b 0)) = together (lo j b) (hi j b) :=
    funext ((by decide : ∀ j b a, decide (sign a j = sign b 0) = together (lo j b) (hi j b) a) j b)
  have t : (fun a => decide (colsign a j 0 = sign b 0)) = (fun a => decide (sign a 0 = sign b 0)) :=
    funext ((by decide : ∀ j b a, decide (colsign a j 0 = sign b 0) = decide (sign a 0 = sign b 0)) j b)
  rw [a,t,Obs.split_pair _ (ne j b),Matrix.add_mul] at h
  exact h

theorem on_band (j : J) (b : I) :
    Square.Close (ε/2) (g.atC (lo j b)) (g.atC (lo j b) * band (g.q j) b) := by
  have t := (pair_band g j b).lproj ((g.p 0).Eproj (lo j b))
  unfold Snap.atC at *
  rw [Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,((g.p 0).Eproj _).isIdempotentElem.eq,
    Obs.Eorth _ (ne j b),Matrix.zero_mul,add_zero] at t
  exact t

abbrev target (x : J) (a : I) := (g.p x).P a

theorem off (x : J) (hx : x ≠ 0) (m : J) :
    Square.Close (5*ε) (seed g * L (g.u x m) (start g)) 0 := by
  have e : 0 ≠ move m := by revert m; decide
  have t := Square.Close.lproj (g.relay x hx m 0) ((g.p 0).Eproj 0)
  rw [plus_zero,R,Snap.atC,Snap.atC,← Matrix.mul_assoc _ (_ * T),
    ← Matrix.mul_assoc _ ((g.p 0).E _),Obs.Eorth _ e,Matrix.zero_mul,Matrix.zero_mul] at t
  exact t

theorem expand_left (x : J) (hx : x ≠ 0) (a : I) :
    Square.Close (15*ε) ((4:ℂ) • (seed g * (target g x a * start g))) (start g) := by
  have q (m : J) : Square.Close (5*ε)
      (seed g * (Square.pm (ch (gray a) m) • L (g.u x m) (start g))) 0 := by
    rw [Matrix.mul_smul]
    simpa only [smul_zero] using (off g x hx m).pm (ch (gray a) m)
  have v := (Square.Close.refl (start g)).add (Square.Close.sum q)
  rw [← Matrix.mul_smul,show target g x a = (g.p x).E (gray a) by rw [Obs.E,gray_gray],
    Obs.expand_apply,Matrix.mul_add,stay,Matrix.mul_sum]
  simp only [Finset.sum_const_zero,add_zero,zero_add,Fintype.card_fin,Nat.cast_ofNat] at v
  exact v.mono (by linarith)

theorem to_alice (x : J) (hx : x ≠ 0) (a : I) :
    ∃ u : U d, Square.Close (15*ε) (u.val * start g) ((2:ℂ) • (target g x a * start g)) := by
  let F := (2:ℂ) • (target g x a * seed g)
  have e : F * start g = (2:ℂ) • (target g x a * start g) := by
    unfold F
    rw [Matrix.smul_mul,Matrix.mul_assoc,stay]
  have q : Square.Close (15*ε) (Fᴴ*F*start g) (start g) := by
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

abbrev cut (j : J) (b : I) := g.W (lo j b) (hi j b)
abbrev base (j : J) (b : I) := g.atC (lo j b)

theorem escapes (j : J) (b : I) :
    Square.Close (11/2*ε) (base g j b * ((g.q j).row 1).val * cut g j b) 0 := by
  have h := (Square.Close.symm (g.shift_step (move j) (hi j b))).rproj (g.Wproj (lo j b) (hi j b))
  rw [R,middle,L,backjump,Matrix.mul_assoc (g.F _).val] at h
  have z := (g.W_drop (ne j b)).symm.left (g.F (move j))
  rw [Matrix.mul_zero] at z
  exact (h.trans z).mono (by linarith)

theorem main_term (j : J) (b : I) :
    Square.Close (1*ε) ((2:ℂ) • (base g j b * cell g j b))
      (base g j b + pm (sign b 1) • (base g j b * ((g.q j).row 1).val)) := by
  rw [← Matrix.mul_smul,cell,band_sum,Matrix.mul_add,Matrix.mul_smul,
    ← Matrix.mul_assoc]
  have p := (on_band g j b).symm
  exact (p.add ((p.right _).pm _)).mono (by linarith)

theorem back (j : J) (b : I) :
    Square.Close (7*ε) ((2:ℂ) • (base g j b * cell g j b * cut g j b)) (base g j b) := by
  have t := (main_term g j b).rproj (g.Wproj (lo j b) (hi j b))
  rw [Matrix.smul_mul,Matrix.add_mul,Matrix.smul_mul] at t
  have a := (escapes g j b).pm (sign b 1)
  rw [smul_zero] at a
  have w := (g.W_keep (lo j b) (hi j b)).symm.add a
  rw [add_zero] at w
  exact (t.trans w).mono (by linarith)

theorem back_cut (j : J) (b : I) :
    Square.Close (8*ε) ((2:ℂ) • (base g j b * cut g j b * cell g j b * cut g j b))
      (base g j b) := by
  have a := ((g.W_keep (lo j b) (hi j b)).symm.rproj
    ((g.q j).proj b)).rproj (g.Wproj (lo j b) (hi j b))
  have t := times a 2
  rw [Complex.norm_ofNat] at t
  exact (t.trans (back g j b)).mono (by linarith)

theorem prepare (j : J) (b : I) :
    ∃ v : U k, Square.Close ((8+283/400)*ε) (base g j b * v.val)
      (factor • (base g j b * cell g j b)) := by
  let V := factor • (cut g j b * cell g j b)
  have m : Square.Close (8*ε) (base g j b * V * Vᴴ) (base g j b) := by
    have a : (cell g j b)ᴴ = cell g j b := ((g.q j).proj b).isSelfAdjoint
    have e : (cut g j b)ᴴ = cut g j b :=
      (g.Wproj (lo j b) (hi j b)).isSelfAdjoint
    have w : cell g j b * cell g j b = cell g j b := ((g.q j).proj b).isIdempotentElem
    unfold V
    rw [conjTranspose_smul,conjTranspose_mul,a,e]
    have m' : star factor * factor = 2 := (mul_comm _ _).trans modulus
    simp only [Matrix.mul_smul,Matrix.smul_mul,smul_smul]
    first | rw [modulus] | rw [m']
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc (cell g j b) (cell g j b),w]
    simpa only [Matrix.mul_assoc] using back_cut g j b
  obtain ⟨v,p⟩ := round_right _ _ m
  have t := times ((g.W_keep (lo j b) (hi j b)).symm.rproj ((g.q j).proj b)) factor
  refine ⟨v,?_⟩
  unfold V at p
  rw [Matrix.mul_smul,← Matrix.mul_assoc] at p
  exact (p.trans t).mono (by nlinarith only [factor_small,g.pos])

theorem to_bob (j : J) (b : I) :
    ∃ v : U k, Square.Close ((13+283/400)*ε) (start g * v.val)
      (factor • L (g.F (lo j b)) (base g j b * cell g j b)) := by
  obtain ⟨v,h⟩ := prepare g j b
  have p := (Square.Close.symm (g.to_zero (lo j b))).right v
  have q := h.left (g.F (lo j b))
  rw [L,R,Matrix.mul_assoc (g.F _).val] at p
  rw [Matrix.mul_smul] at q
  refine ⟨g.B (lo j b)*v,?_⟩
  change Square.Close _ (R (g.B (lo j b)*v) (start g)) _
  rw [R_mul]
  exact (p.trans q).mono (by linarith)

#print axioms factor_small
#print axioms to_alice
#print axioms to_bob
end Flow

end
end MIPStar.Connes.Phase3Small
