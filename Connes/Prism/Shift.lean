module

public import Connes.Prism.Path
public import Connes.Twine.Circuit

@[expose] public section
/-! Cope with negative primary activations and verify the assignment of
anticommutators to occurrences in each recovery stage. -/
namespace MIPStar.Connes.Prism

open Matrix ThomGame.Analysis Square Trit Clip MIPStar.Connes.Cross
noncomputable section
variable {d k l w t n : ℕ} {δ : ℝ} {T : Rect d k} {Q : Clip.Bits w k}
  {s : Scheme l w} {f : Plan l w} {g : Registers T Q δ}

theorem clear_sign {i j k : Fin w} (b c : Bool)
    (e : Law g (i,Trit.bit b) (j,Trit.bit c) (k,Trit.bit (b ^^ c)) n) :
    Law g (i,0) (j,0) (k,0) n := by
  rw [Law,bit_u,bit_u,bit_u,← twist_mul,← mul_twist,twist_xor] at e
  have t := e.signed (b ^^ c)
  rw [twist_xor,twist_xor,Bool.xor_self] at t
  exact t

def planned (s : Scheme l w) (f : Plan l w) (n : ℕ) (xs : List (Fin w × Fin w)) :=
  (List.finRange w).all fun y =>
    match f y with
    | .key .. => true
    | .pair i j _ _ m =>
      decide (m ≠ n+1) || decide (((s i).key.1,(s j).key.1) ∈ xs)

theorem confirm {xs : List (Fin w × Fin w)} (a : planned s f n xs = true)
    (e : ∀ p ∈ xs, Slide T (8*price δ (budget t)) (g.u (p.1,0)) (g.u (p.2,0)) true) :
    ∀ y i j b c, f y = Lens.pair i j b c (n+1) →
      Slide T (8*price δ (budget t)) (g.u ((s i).key.1,0)) (g.u ((s j).key.1,0)) true := by
  intro y i j b c h
  have k := List.all_eq_true.mp a y (by simp)
  simp [h] at k
  exact e ((s i).key.1,(s j).key.1) k

#print axioms clear_sign
#print axioms confirm
end
end MIPStar.Connes.Prism
