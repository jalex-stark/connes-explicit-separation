import Connes.Phase3Wing.Compression
import Deprecated.Connes.Phase3Wing.Sector

/-! Declarations formerly in `Connes.Phase3Wing.Compression` that no main theorem uses. -/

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

variable {schema : Scheme l w} {f : Plan l w} {Z : Fin l → Obs d} {n m : ℕ}

#print axioms anti
end
end MIPStar.Connes.Phase3Wing.Balance
