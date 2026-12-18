module

public import Connes.Twine.Flip

@[expose] public section
/-! The whole branch reconstruction, expressed in terms of the pin data
and the propagation budget of the main proof. -/
namespace MIPStar.Connes.Twine

open Matrix ThomGame.Analysis Square Trit Clip MIPStar.Connes.Cross
noncomputable section
variable {d k w : ℕ} {T : Rect d k} {δ : ℝ}
  {Q : Clip.Bits w k} {g : Registers T Q δ}
  {p q r b x : Pin w} {n t : ℕ}

theorem price_five (e : 5*(n+1) ≤ t+1) (h : 0 ≤ δ) :
    5*price δ n ≤ price δ t := by
  unfold price
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast e

theorem aux {p q r x : U d} {P R X : U k}
    (c : Square.Close (2048*δ) (L q (T+L p T)) (L r (T+L p T)))
    (u : Slide T (2048*δ) p q false) (v : Slide T (2048*δ) p r false)
    (z : Slide T (2048*δ) r x false) (m : Slide T (8*price δ n) q x true)
    (pp : Step (80*δ) T T p P) (rr : Step (80*δ) T T r R)
    (xx : Step (80*δ) T T x X)
    (qq : q*q = 1) (hd : 0 ≤ δ) :
    Square.Close (33*price δ n) (L x (T+L p T)+L p (L x (T+L p T)))
      (-(L x (T+L p T)+L p (L x (T+L p T)))) := by
  have y : Twine.Fixed T (2048*δ) p (q*r) := fixed_of_branch c qq
  have aa := m.prepend z rr
  have ee := u.append v rr
  rw [show (true ^^ false) = true by decide] at aa
  rw [show (false ^^ false) = false by decide] at ee
  have ll := compression y aa ee pp xx
  dsimp only at ll
  exact ll.mono (by linarith only [hd,price_base hd n])

theorem circuit {p q r b x : U d} {P R B X : U k}
    (c : Square.Close (2048*δ) (L q (T+L p T)) (L r (T+L p T)))
    (u : Slide T (2048*δ) p q false) (v : Slide T (2048*δ) p r false)
    (z : Slide T (2048*δ) r x false) (h : Slide T (2048*δ) b x false)
    (s : Slide T (8*price δ n) b p true) (m : Slide T (8*price δ n) q x true)
    (pp : Step (80*δ) T T p P) (rr : Step (80*δ) T T r R)
    (bb : Step (80*δ) T T b B) (xx : Step (80*δ) T T x X)
    (qq : q*q = 1) (hd : 0 ≤ δ) : Slide T (66*price δ n) x p true := by
  have ll := aux c u v z m pp rr xx qq hd
  have ii := anti s h bb pp xx ll
  exact ii.mono (by linarith only [hd,price_base hd n])

/-- The selector B reverses P while preserving X. The selector Q does the
reverse. This forces R to be the product QP when the comparison at P+ is
known and R commutes with both P and X. -/
theorem recover_pin (c : g.Branch p q r)
    (u : AtVec T (2048*δ) (g.u p * g.u q) (g.u q * g.u p))
    (v : AtVec T (2048*δ) (g.u p * g.u r) (g.u r * g.u p))
    (z : AtVec T (2048*δ) (g.u r * g.u x) (g.u x * g.u r))
    (h : AtVec T (2048*δ) (g.u b * g.u x) (g.u x * g.u b))
    (s : Slide T (8*price δ n) (g.u b) (g.u p) true)
    (m : Slide T (8*price δ n) (g.u q) (g.u x) true)
    (e : 5*(n+1) ≤ t+1) :
    Law g q p r t := by
  have hd := g.nonneg
  have hw := price_base hd n
  have w := circuit c u v z h s m (g.mirrored p) (g.mirrored r)
    (g.mirrored b) (g.mirrored x) (g.involution q) g.nonneg
  have ex : Slide T (66*price δ n) (g.u x) (g.u r) false :=
    AtVec.mono z.symm (by linarith only [hd,hw])
  have law := g.complete (i := x) c w ((switch m).mono (by linarith only [hd,hw])) ex
    (by linarith only [hd,hw])
  unfold Law
  exact law.mono (by linarith only [hd,hw,price_five e hd])

#print axioms recover_pin

end
end MIPStar.Connes.Twine
