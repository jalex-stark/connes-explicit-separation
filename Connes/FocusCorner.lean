import Connes.FocusFrame

/-! FOCUS §2. Shifts and selectors on the corner.
Specialized from the square proof by focus_geometry.py. -/
namespace MIPStar.Connes.Square
open Matrix AltPort Win Finset
noncomputable section
variable {d k : ℕ} {ε : ℝ} {T : Rect d k}

namespace Sharp
variable (g : Sharp T ε)

/-- Unnormalized vector in the indicated corner. -/
def atC (i : I) := (g.p 0).E i * T

theorem shift_term (i j : I) (m : J) :
    Close (40*ε) (pm (ch j m) • L (g.F i) (L (g.u 0 m) T))
      (pm (ch (plus i j) m) • L (g.u 0 m) (L (g.F i) T)) := by
  have h := g.slide i m
  rw [Slide,AtVec,L_mul,L_twist,L_mul] at h
  have t := h.pm (ch j m)
  rw [smul_smul,mul_comm (pm _) (pm _),← pm_xor,ch_plus] at t
  exact t

theorem shift_corner (i j : I) :
    Close (30*ε) (L (g.F i) (g.atC j)) ((g.p 0).E (plus i j) * L (g.F i) T) := by
  apply close_four
  rw [atC,L,← Matrix.mul_smul,Obs.expand_apply,Obs.expand_apply]
  rw [Matrix.mul_add,Matrix.mul_sum]
  simp only [Matrix.mul_smul]
  have h := (Close.refl (L (g.F i) T)).add (Close.sum (g.shift_term i j))
  exact h.mono (by rw [Fintype.card_fin]; norm_num; linarith)

theorem shift_step (i j : I) :
    Step (32*ε) (g.atC j) (g.atC (plus i j)) (g.F i) (g.B i) := by
  have a := Close.lproj (g.F_mate i) ((g.p 0).Eproj (plus i j))
  rw [R,← Matrix.mul_assoc _ T] at a
  exact ((g.shift_corner i j).trans a).mono (by linarith only [g.pos])

#print axioms shift_step

end Sharp

namespace Sharp
variable (g : Sharp T ε)

theorem from_zero (i : I) :
    Step (32*ε) (g.atC 0) (g.atC i) (g.F i) (g.B i) := by
  simpa only [plus_zero] using g.shift_step i 0

theorem to_zero (i : I) :
    Step (32*ε) (g.atC i) (g.atC 0) (g.F i) (g.B i) := by
  simpa only [plus_self] using g.shift_step i i
end Sharp

variable {i j : I}

namespace Sharp
variable (g : Sharp T ε)

def W (i j : I) := (g.q (sep i j)).pick (chosenB i j)

theorem Wproj (i j : I) : IsStarProjection (g.W i j) := Obs.pick_proj _ _

theorem complement (h : i ≠ j) : g.W i j + g.W j i = 1 := by
  rw [W,W,sep_flip j i,funext (chosen_opp i j h)]
  exact Obs.pick_not _ _

theorem selector (i j : I) :
    Close ε ((g.p 0).pick (chosen i j) * T) (T * g.W i j) := by
  have m : Depends (sep i j) (chosen i j) := by
    intro a b h
    rw [chosen,chosen,h]
  have t := (g.test 0 (sep i j)).all (chosen i j) (chosenB i j) m (by
    intro a b u
    rw [chosen,chosenB,beq_iff_eq.mp u])
  exact t.mono (by linarith only [g.pos])

theorem W_keep (i j : I) : Close ε (g.atC i) (g.atC i * g.W i j) := by
  have a := (g.selector i j).lproj ((g.p 0).Eproj i)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,Obs.E, Obs.pick, Obs.at_left,chosen_yes] at a
  simpa only [bit,if_true,one_smul] using a

theorem W_drop (h : i ≠ j) : Close ε 0 (g.atC j * g.W i j) := by
  have a := (g.selector i j).lproj ((g.p 0).Eproj j)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,Obs.E, Obs.pick, Obs.at_left,chosen_no i j h] at a
  simpa only [bit,Bool.false_eq_true,if_false,zero_smul,Matrix.zero_mul] using a

/-- Project by the pair *before* spending the comparison error. -/
theorem W_pair (h : i ≠ j) :
    Close ε (g.atC i) ((g.atC i+g.atC j)*g.W i j) := by
  let p := g.p 0
  have hp : IsStarProjection (p.E i + p.E j) := by
    constructor
    · change (_ + _) * (_ + _) = _
      rw [add_mul,mul_add,mul_add,p.Eorth h,p.Eorth h.symm,
        (p.Eproj i).isIdempotentElem.eq,(p.Eproj j).isIdempotentElem.eq,zero_add,add_zero]
    · rw [IsSelfAdjoint,star_add,(p.Eproj i).isSelfAdjoint,(p.Eproj j).isSelfAdjoint]
  have a := (g.selector i j).lproj hp
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,add_mul,Obs.E,Obs.E,Obs.pick,
    Obs.at_left,Obs.at_left,chosen_yes,chosen_no i j h,Matrix.add_mul] at a
  simpa only [bit,if_true,Bool.false_eq_true,if_false,one_smul,zero_smul,add_zero,
    Matrix.add_mul,Matrix.zero_mul] using a

#print axioms W_pair

end Sharp

end
end MIPStar.Connes.Square
