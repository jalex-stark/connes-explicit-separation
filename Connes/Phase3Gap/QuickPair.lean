import Connes.FocusWitness

/-! Keep the half-unit bounds for selectors and sides through the
projection to a single corner. The two diagonal error terms land in
orthogonal row spaces. -/
namespace MIPStar.Connes.Phase3Gap.Quick
open Square Square.Sharp Matrix AltPort Win Finset
noncomputable section
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} {i j l : I} (g : Sharp T ε)
set_option maxHeartbeats 1600000
set_option maxRecDepth 16384

theorem select (i j : I) :
    Square.Close (ε/2) ((g.p 0).pick (chosen i j) * T) (T * g.W i j) := by
  have m : Depends (sep i j) (chosen i j) := by
    intro a b h
    rw [chosen,chosen,h]
  have t := (g.test 0 (sep i j)).all (chosen i j) (chosenB i j) m (by
    intro a b u
    rw [chosen,chosenB,beq_iff_eq.mp u])
  exact t

theorem two (h : i ≠ j) :
    Square.Close (ε/2) (g.atC i) ((g.atC i+g.atC j)*g.W i j) := by
  let p := g.p 0
  have hp : IsStarProjection (p.E i + p.E j) := by
    constructor
    · change (_ + _) * (_ + _) = _
      rw [add_mul,mul_add,mul_add,p.Eorth h,p.Eorth h.symm,
        (p.Eproj i).isIdempotentElem.eq,(p.Eproj j).isIdempotentElem.eq,zero_add,add_zero]
    · rw [IsSelfAdjoint,star_add,(p.Eproj i).isSelfAdjoint,(p.Eproj j).isSelfAdjoint]
  have a := (select g i j).lproj hp
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,add_mul,Obs.E,Obs.E,Obs.pick,
    Obs.at_left,Obs.at_left,chosen_yes,chosen_no i j h,Matrix.add_mul] at a
  simpa only [bit,if_true,Bool.false_eq_true,if_false,one_smul,zero_smul,add_zero,
    Matrix.add_mul,Matrix.zero_mul] using a

def Near (i j : I) (x : U d) (s : U k) :=
  Square.Close (2*ε) (L x (g.atC i+g.atC j)) (R s (g.atC i+g.atC j))

theorem compare (h : i ≠ j) (q : Obs k) (c : Bits)
    (a : Square.Close (ε/2) ((g.p 0).pick (together i j)*T) (T*q.pick c))
    (p : Obs d) (b : Bits)
    (w : Square.Close ε (L (p.spin b) T*q.pick c) (R (q.row 1) T*q.pick c)) :
    Near g i j (p.spin b) (q.row 1) := by
  have m := a
  rw [Obs.split_pair _ h,Matrix.add_mul] at m
  change Square.Close (ε/2) (g.atC i+g.atC j) (T*q.pick c) at m
  have t := w
  have eq1 : L (p.spin b) T * q.pick c = L (p.spin b) (T*q.pick c) :=
    Matrix.mul_assoc _ _ _
  have eq2 : R (q.row 1) T * q.pick c = R (q.row 1) (T*q.pick c) := by
    unfold R
    rw [Matrix.mul_assoc,Matrix.mul_assoc,Obs.row,Obs.pick_comm]
  change Square.Close ε (L (p.spin b) T * q.pick c) (R (q.row 1) T * q.pick c) at t
  rw [eq1,eq2] at t
  exact (((m.L _).trans t).trans (m.symm.R _)).mono (by linarith)

variable {g} {x y z : U d} {s t v : U k} {a b : ℝ}

theorem Near.approx (p : Near g i j x s) (h : i ≠ j) :
    Square.Close (5/2*ε) (L x (g.atC i)) (g.proxy i j s) := by
  have m := (two g h).L x
  have t := Square.Close.rproj p (g.Wproj i j)
  rw [L,L,← Matrix.mul_assoc] at m
  exact (m.trans t).mono (by linarith)

theorem Near.change (p : Near g i j x s) (q : Near g i j y s) (h : i ≠ j) :
    AtVec (g.atC i) (5*ε) x y :=
  ((p.approx h).trans (q.approx h).symm).mono (by linarith)

theorem Near.diagonal (p : Near g i j x s) (h : i ≠ j) :
    Square.Close (5/2*ε) ((g.p 0).E i * L x (g.atC i)) (R s (g.atC i) * g.W i j) := by
  have m := (p.approx h).lproj ((g.p 0).Eproj i)
  unfold proxy R at m
  rw [← Matrix.mul_assoc _ _ (g.W i j), ← Matrix.mul_assoc _ _ s.val,
    atC,atC,Matrix.mul_add,← Matrix.mul_assoc _ _ T,← Matrix.mul_assoc _ _ T,
    ((g.p 0).Eproj i).isIdempotentElem.eq,Obs.Eorth _ h, Matrix.zero_mul,add_zero] at m
  exact m

theorem Near.off (p : Near g i j x s) (h : i ≠ j) (li : l ≠ i) (lj : l ≠ j) :
    Square.Close (5/2*ε) ((g.p 0).E l * L x (g.atC i)) 0 := by
  have m := (p.approx h).lproj ((g.p 0).Eproj l)
  unfold proxy R at m
  rw [← Matrix.mul_assoc _ _ (g.W i j), ← Matrix.mul_assoc _ _ s.val,
    atC,atC,Matrix.mul_add,← Matrix.mul_assoc _ _ T,← Matrix.mul_assoc _ _ T,
    Obs.Eorth _ li,Obs.Eorth _ lj] at m
  simpa only [Matrix.zero_mul,zero_add] using m

theorem Near.infer_diag {g : Sharp T ε} (p : Near g i j x s)
    (q : Near g l j y t) (ij : i ≠ j) (lj : l ≠ j) (il : i ≠ l)
    (path : Step a (g.atC i) (g.atC l) z v) (f : Bool) (e : y * twist f z = x) :
    g.diag i j s ≤ a+5*ε := by
  have w := Square.Close.L (path.signed f) y
  rw [← Square.L_mul,e,Square.LR] at w
  have w' := w.lproj ((g.p 0).Eproj i)
  rw [R,← Matrix.mul_assoc _ _ (twist f v).val] at w'
  have r := (q.off lj il ij).R (twist f v)
  rw [R,R,Matrix.zero_mul] at r
  have k := (((p.diagonal ij).symm.trans w').trans r).mono
    (show 5/2*ε+a+5/2*ε ≤ a+5*ε by linarith)
  rw [Square.Close,sub_zero] at k
  exact k

theorem diff (X Y : Rect d k) (h : Xᴴ * Y = 0) :
    size (X-Y)^2 = size X^2 + size Y^2 := by
  rw [size,rectHSNorm_sub_sq,h,matrixTraceReal_gram,matrixTraceReal_gram]
  simp [size, matrixTraceReal]

theorem Near.exchange (p : Near g i j x s) (h : i ≠ j)
    (u : g.diag i j s ≤ a) (v : g.diag j i s ≤ b)
    {w : ℝ} (hw : 0 ≤ w) (price : a^2 + b^2 ≤ w^2) :
    Step (5/2*ε+w) (g.atC i) (g.atC j) x s := by
  apply (p.approx h).trans
  have e : g.proxy i j s - R s (g.atC j) =
      R s (g.atC i) * g.W i j - R s (g.atC j) * g.W j i := by
    have r := congrArg (fun q => R s (g.atC j) * q) (g.complement h)
    dsimp at r
    rw [Matrix.mul_add,Matrix.mul_one] at r
    unfold proxy
    rw [R,Matrix.add_mul,Matrix.add_mul]
    unfold R at *
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_assoc,r])
  rw [Square.Close,e]
  have o : (R s (g.atC i) * g.W i j)ᴴ * (R s (g.atC j) * g.W j i) = 0 := by
    have adj : ((g.p 0).E i)ᴴ = (g.p 0).E i := ((g.p 0).Eproj i).isSelfAdjoint
    simp only [R,atC,conjTranspose_mul,adj,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((g.p 0).E i) ((g.p 0).E j),Obs.Eorth _ h]
    simp
  apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) hw).mp
  rw [diff _ _ o]
  exact (add_le_add (pow_le_pow_left₀ (rectHSNorm_nonneg _ _) u 2)
    (pow_le_pow_left₀ (rectHSNorm_nonneg _ _) v 2)).trans price

#print axioms Near.exchange
#print axioms Near.infer_diag
end
end MIPStar.Connes.Phase3Gap.Quick
