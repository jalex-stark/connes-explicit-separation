import Connes.Phase3Wing.Sector

/-! Keep the factor one half each time a compression is compared with
its negative. The off-diagonal terms use only the observed clashes. -/
namespace MIPStar.Connes.Phase3Wing.Balance
open Matrix AltPort Square Trit Clip Cross Prism BlockWing
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 32768

section
open Twine (even odd radd lneg eq_opp)
variable {d k : ℕ} {T : Rect d k} {δ α β η : ℝ}
  {p x b : U d} {v u : U k}

theorem anti (s : Slide T α b p true) (m : Slide T β b x false)
    (g : Step η T T b v) (h : Step η T T p u) {z : U k} (r : Step η T T x z)
    (a : Square.Close δ (L x (T+L p T)+L p (L x (T+L p T)))
      (-(L x (T+L p T)+L p (L x (T+L p T))))) :
    Slide T (δ/2+2*α+2*β+7*η) x p true := by
  have u := m.append s h
  have y := s.append m r
  have f := s.append u (r.comp h)
  have i := (even m g).add (even f g)
  rw [← add_L,← radd] at i
  have j := (odd u g).add (odd y g)
  rw [← add_L,← neg_add,← radd] at j
  let Y := L x T + L (p*(x*p)) T
  let Z := L (x*p) T + L (p*x) T
  have bt : Square.Close δ (Y+Z) (-(Y+Z)) := by
    rw [Square.Close] at a ⊢
    unfold Y Z
    simp only [add_L,L_mul] at a ⊢
    convert a using 2
    abel
  have c := eq_opp bt
  have t := c.L b
  rw [lneg] at t
  have e := ((i.symm.trans t).trans j.neg).R v⁻¹
  rw [neg_neg,← R_mul,← R_mul,mul_inv_cancel,R_one,R_one] at e
  have k := (show Square.Close _ Y Z from e).symm.trans c
  change Square.Close _ (L (x*p) T) (L (-(p*x)) T)
  rw [L_neg]
  exact (eq_opp k).mono (by linarith only)

end

variable {d k l w : ℕ} {T : Rect d k} {δ a : ℝ} {Q : Clip.Bits w k} {g : Registers T Q δ}
  {X Y : Obs d} {p q s : Pin w} {B S : U d} {V : U k} {F : M d}

theorem diagonal (h : Aligned T F B δ) (e : Slide T a B S true)
    (m : Step (80*δ) T T S V) :
    Square.Close (a/2+745*δ) (F*L S (F*T)) 0 := by
  have t := right_slot h.toSlot m h.proj h.back
  have x := (anti_slot h.toSlot e).lproj h.proj
  have z := ((h.front.L S).lproj h.proj).neg
  rw [Matrix.mul_neg] at x
  have r := half ((t.symm.trans x).trans z)
  exact Wire.at_zero (r.trans (by linarith only))

theorem control (g : Registers T Q δ)
    (h : Meet T X (Clip.read Q p) (Clip.read Q q) δ)
    (k : Square.Close (3*δ) (active Y*T) (T*Clip.read Q s))
    (c : Clash T (seen X 0) (seen X 1) (seen Y 0) (seen Y 1) δ)
    (u : Slide T a (g.u q) (g.u s) true) :
    Square.Close (a+6014*δ) (active X * L (g.u s) (active X*T)) 0 := by
  have x := port h (Clip.proj Q _) (Clip.proj Q _)
  have y := x.swap
  rw [← read_flip] at y
  have f := aligned g q x
  have b := aligned g (flip q) y
  have r : Slide T a (g.u (flip q)) (g.u s) true := by
    rw [Registers.flipped]
    exact slide_bits true false u
  have d₀ := Balance.diagonal f u (g.mirrored s)
  have d₁ := Balance.diagonal b r (g.mirrored s)
  have k' := key_act g s k
  have j₀ := middle b.toSlot f.proj (seen_proj Y 1) c.fj c.hg
  have j₁ := middle f.toSlot b.proj (seen_proj Y 0) c.gh c.jf
  have m₀ := mixed b.toSlot f.proj (X.ok.orth 0 1 (by decide)) (seen_sum Y 0) k' j₀
  have m₁ := mixed f.toSlot b.proj (X.ok.orth 1 0 (by decide)) (seen_sum Y 1) k' j₁
  have z := (d₀.add m₀).add (m₁.add d₁)
  rw [zero_add,zero_add,← Matrix.mul_add (seen X 0),← Matrix.mul_add (seen X 1),
    ← Matrix.add_mul (seen X 0) (seen X 1),← add_L,
    ← Matrix.add_mul (seen X 0) (seen X 1)] at z
  exact z.mono (by linarith)

theorem collapse (g : Registers T Q δ)
    (h : Meet T X (Clip.read Q p) (Clip.read Q q) δ)
    (k : Square.Close (3*δ) (active Y*T) (T*Clip.read Q s))
    (c : Clash T (seen X 0) (seen X 1) (seen Y 0) (seen Y 1) δ)
    (u : Slide T (a) (g.u q) (g.u s) true) :
    Vanishes T (8*a+49760*δ) (g.u p) (g.u s) := by
  have b := factor (factor (Balance.control g h k c u))
  rw [zero_add,zero_add,← patch_sign (active_proj X)] at b
  have z := (patch_move (key_act g p h.key) (g.mirrored s) (g.mirrored p)).trans b
  have t := z.neg.symm
  rw [neg_zero] at t
  exact (z.trans t).mono (by linarith only)

variable {schema : Scheme l w} {f : Plan l w} {Z : Fin l → Obs d} {n m : ℕ}

theorem vanish (h : Scope schema f n g Z)
    (y : Fin w) (i j : Fin l) (p q u : Pin w)
    (t : f y = Lens.pair i j 0 0 (m+1))
    (e : (schema i).key = p) (b : (schema j).key = u) (c : q ∈ (cut schema f n i).tests)
    (d : Slide T a (g.u q) (g.u u) true) :
    Vanishes T (8*a+49760*δ) (g.u p) (g.u u) := by
  subst p
  subst u
  exact Balance.collapse g ((h.raw i).tests _ c) (h.raw j).key (h.opposed y i j m t) d

#print axioms anti
#print axioms vanish
end
end MIPStar.Connes.Phase3Wing.Balance
