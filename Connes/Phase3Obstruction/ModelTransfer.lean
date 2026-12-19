import Connes.Phase3Obstruction.ModelReplica

/-! Compare entire endpoint words after conjugating the base section.
The change of generator appears in only one coordinate and its
commutator. Account for each right suffix at its original size. -/
namespace MIPStar.Connes.Phase3Obstruction.Model
open AltPort Crown Crown.Grid ConnesSeven FiveSharp
set_option maxHeartbeats 850000
set_option maxRecDepth 12000
variable {d : ℕ} {D : CMatrix d} {x y z a b r : UnitaryMatrix d} {ε α β : ℝ}

theorem powerChange (h : WeightedNear D α x y) (u : disp x D ≤ β) (i : F) :
    WeightedNear D (18*(α+2*β)) (x^i.val) (y^i.val) := by
  have t (n : ℕ) : WeightedNear D (n*(α+2*β)) (x^n) (y^n) := by
    induction n with
    | zero => rw [pow_zero,pow_zero,Nat.cast_zero,zero_mul];exact .refl _ _
    | succ n ih =>
      rw [pow_succ,pow_succ,Nat.cast_succ]
      exact (ih.mul h).mono (by linarith only [u])
  exact (t i.val).mono (mul_le_mul_of_nonneg_right (Residue.val_bound i)
    (by linarith only [h.pos,u,disp_pos x D]))

theorem conjugateMul (r a b : UnitaryMatrix d) :
    ad r (a*b) = ad r a * ad r b := by unfold ad; group

theorem changeSection (u : disp x D ≤ 7*ε) (v : disp y D ≤ 7*ε)
    (h : WeightedNear D (53*ε) x (ad r a)) (w : y = ad r b) (i j k : F) :
    WeightedNear D (6642*ε) (section19 x y i j k) (ad r (section19 a b i j k)) := by
  have c : disp (ck x y) D ≤ 28*ε := (disp_ck _ _ _).trans (by linarith only [u,v])
  have g : WeightedNear D (176*ε) (ck x y) (ck (ad r a) y) :=
    (Accel.comm_pair h (WeightedNear.refl D y)).mono (by linarith only [u,v])
  have p := ((powerChange h u i).right (y^j.val)).mul (powerChange g c k)
  simp only [section19,conjugateMul,ad_pow,ad_ck,←w]
  exact p.mono (by linarith only [disp_digit v j,disp_digit c k])

theorem transfer (u : disp x D ≤ 7*ε) (v : disp y D ≤ 7*ε)
    (h : WeightedNear D (53*ε) x (ad r a)) (w : y = ad r b) (l : disp r D ≤ 3*ε)
    {s t : UnitaryMatrix d} {i j k i' j' k' : F}
    (z : disp s D ≤ 126*ε) (e : WeightedNear D (1206*ε) s (ad r t))
    (p : WeightedNear D (α*ε) (section19 a b i j k*t) (section19 a b i' j' k')) :
    WeightedNear D ((α+14748)*ε) (section19 x y i j k*s) (section19 x y i' j' k') := by
  have c := changeSection u v h w
  have g := (c i j k).mul e
  rw [←conjugateMul] at g
  have m := (p.left r).right r⁻¹
  rw [disp_inv] at m
  exact ((g.trans m).trans (c i' j' k').symm).mono (by linarith only [z,l])

theorem copyForward (h : Replica D ε x y) (u : disp x D ≤ 7*ε) (v : disp y D ≤ 7*ε)
    (n i j k : F) :
    WeightedNear D ((21450*arc n + 15400 + delta n j k)*ε)
      (section19 x y i j k*x^n.val) (section19 x y (i+n) j (k-n*j)) ∧
    WeightedNear D ((4590*arc n + 15400)*ε)
      (section19 x y i j k*y^n.val) (section19 x y i (j+n) k) := by
  obtain ⟨r,a,b,p,m,t,w⟩ := h
  have s := forward p n i j k
  have e : WeightedNear D (1206*ε) (x^n.val) (ad r (a^n.val)) := by
    rw [ad_pow]
    exact (powerChange t u n).mono (by linarith)
  have e' : WeightedNear D (1206*ε) (y^n.val) (ad r (b^n.val)) := by
    rw [ad_pow,←w]
    exact (WeightedNear.refl _ _).mono (by linarith only [p.pos])
  have j₁ : disp (x^n.val) D ≤ 126*ε := (disp_digit u n).trans_eq (by ring)
  have j₂ : disp (y^n.val) D ≤ 126*ε := (disp_digit v n).trans_eq (by ring)
  exact ⟨(transfer u v t w m j₁ e s.1).mono (by linarith only [p.pos]),
    (transfer u v t w m j₂ e' s.2).mono (by linarith only [p.pos])⟩

#print axioms copyForward
end MIPStar.Connes.Phase3Obstruction.Model
