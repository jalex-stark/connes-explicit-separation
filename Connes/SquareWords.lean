module

public import Connes.SquareLink

@[expose] public section
/-! LINEAR §2. A telescoping walk pays the mirror costs of the
unchanged suffix, once in each direction. -/
namespace MIPStar.Connes.Square.Trial

open Win
noncomputable section
variable {n m d k : ℕ} {ε a b e g η : ℝ} {T : Rect d k} {c : Board n m}
  {x : Fin n} {y : Fin m} {i j l r : I} {f h o p : Bool} {U₁ U₂ U₃ U₄ : U d}
  {s : Trial c T ε}

/-- Compare to the literal product of gate rays, preserving its mirror. -/
def Part (Z : Rect d k) (a b : ℝ) (u v : U d) :=
  AtVec Z a u v ∧ ∃ w, Step b Z Z v w

theorem Part.mul {Z : Rect d k} (u : Part Z a b U₁ U₂) (v : Part Z e g U₃ U₄) :
    Part Z (e+(a+2*g)) (b+g) (U₁*U₃) (U₂*U₄) := by
  obtain ⟨a',m,h₁⟩ := u
  obtain ⟨b',t,h₂⟩ := v
  exact ⟨(b'.left U₁).trans (a'.right h₂), m*t, h₁.comp h₂⟩

/-- A single signed traversal of an occurrence in a tested gate. -/
def Letter (s : Trial c T ε) (η : ℝ) (x : Fin n) (i j : I) (f : Bool) (u : U d) :=
  Part s.Z (129*η) η u (s.ray x i j f)

theorem Hit.letter (u : s.Hit η x y i j f) (v : s.Reads (128*η) y i j U₁) :
    s.Letter η x i j f U₁ :=
  ⟨(Step.same v u).mono (by linarith), _, u⟩

theorem prod3 (e : 0 ≤ η) (a : s.Letter η x i j f U₁)
    (b : s.Letter η x j l h U₂) (t : s.Letter η x l i o U₃) :
    AtVec s.Z (1024*η) (U₁*U₂*U₃) (twist (f ^^ h ^^ o) 1) := by
  have m := (Part.mul (Part.mul a b) t).1
  rw [ray_chain,ray_chain,ray_cycle] at m
  exact m.mono (by linarith)

theorem prod4 (e : 0 ≤ η) (a : s.Letter η x i j f U₁)
    (b : s.Letter η x j l h U₂) (t : s.Letter η x l r o U₃)
    (w : s.Letter η x r i p U₄) :
    AtVec s.Z (1024*η) (U₁*U₂*U₃*U₄) (twist (f ^^ h ^^ o ^^ p) 1) := by
  have m := (Part.mul (Part.mul (Part.mul a b) t) w).1
  rw [ray_chain,ray_chain,ray_chain,ray_cycle] at m
  exact m.mono (by linarith)

#print axioms Hit.letter
#print axioms prod3
#print axioms prod4

end
end MIPStar.Connes.Square.Trial
