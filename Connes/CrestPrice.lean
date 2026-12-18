module

public import Connes.CrestDelta
public import Connes.SquareBudget

@[expose] public section
/-! CREST §2. Use the actual number of comparisons of each occurrence.
Pay for each unchanged right factor twice. -/
namespace MIPStar.Connes.Crest

open Square Win
noncomputable section
variable {n m d k a b g t w : ℕ} {ε η : ℝ} {T : Rect d k} {c : Board n m}
  {s : Trial c T ε} {x : Fin n} {y : Fin m} {i j l r : I} {f h o p : Bool}
  {V A B C D : U d}

def Port (s : Trial c T ε) (η : ℝ) (x : Fin n) (i j : I) (f : Bool) (a : ℕ) (V : U d) :=
  Trial.Part s.Z ((a:ℝ)*η) η V (s.ray x i j f)

theorem port (u : s.Hit η x y i j f) (v : s.Rep η a y i j V) :
    Port s η x i j f (a+1) V := by
  rw [Port,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  exact ⟨Step.same v u,_,u⟩

theorem back (v : s.Rep η a y i j V) : s.Rep η a y j i V⁻¹ := Trial.Reads.inv v

theorem cycle3 (e : 0 ≤ η) (u : Port s η x i j f a A)
    (v : Port s η x j l h b B) (z : Port s η x l i o g C)
    (q : a+b+g+4 ≤ w) :
    Bound s.Z η w (A*B*C) (twist (f ^^ h ^^ o) 1) := by
  have m := (Trial.Part.mul (Trial.Part.mul u v) z).1
  rw [Trial.ray_chain,Trial.ray_chain,Trial.ray_cycle] at m
  have c := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr q : ((a+b+g+4:ℕ):ℝ) ≤ w) e
  push_cast at c
  exact m.mono (by linarith only [c])

theorem cycle4 (e : 0 ≤ η) (u : Port s η x i j f a A)
    (v : Port s η x j l h b B) (z : Port s η x l r o g C) (y : Port s η x r i p t D)
    (q : a+b+g+t+6 ≤ w) :
    Bound s.Z η w (A*B*C*D) (twist (f ^^ h ^^ o ^^ p) 1) := by
  have m := (Trial.Part.mul (Trial.Part.mul (Trial.Part.mul u v) z) y).1
  rw [Trial.ray_chain,Trial.ray_chain,Trial.ray_chain,Trial.ray_cycle] at m
  have c := mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr q : ((a+b+g+t+6:ℕ):ℝ) ≤ w) e
  push_cast at c
  exact m.mono (by linarith only [c])

#print axioms cycle3
#print axioms cycle4

end
end MIPStar.Connes.Crest
