module

public import Connes.Arch.Reflect
public import Connes.CrestWalks
public import Connes.SquarePrecision

@[expose] public section
/-! A reading on six copies of the vector. The argument of SquareExtract
now uses the lower bound on the enlarged vector, then applies exactly the
same normalization and the same loss budget. -/
namespace MIPStar.Connes.Arch

open Square ThomGame.Analysis Matrix Crown
noncomputable section
variable {n m d k b r : ℕ} {T : Rect d k} {c : Board n m} {ε C : ℝ}

def Reading (c : Board n m) (C : ℝ) : Prop :=
  ∀ {d k : ℕ} {T : Rect d k} {ε : ℝ} (s : Trial c T ε),
    ∃ (u : Fin 27 → U (Narrow.triple (doubled d))) (v : Fin 27 → U (Narrow.triple (doubled k))),
      (∀ i, Step (C*ε) (Narrow.state (state s.Z)) (Narrow.state (state s.Z)) (u i) (v i)) ∧
      ∀ i : Fin 41, AtVec (Narrow.state (state s.Z)) (1024*(C*ε))
        (read u (words i)) (target (-1) i)

def Seeding (c : Board n m) (C : ℝ) : Prop :=
  ∀ {d k : ℕ} {T : Rect d k} {ε : ℝ} (s : Trial c T ε),
    ∃ (u : Fin 48 → U d) (v : Fin 48 → U k),
      (∀ i, Step (C*ε) s.Z s.Z (u i) (v i)) ∧ Seed (Crest.Bound s.Z (C*ε) 48) u (-1)

theorem converted (q : Seeding c C) (p : 0 ≤ C) : Reading c (64*C) := by
  intro d k T ε s
  obtain ⟨u,v,h,g⟩ := q s
  have z := mul_nonneg p s.pos
  have w : 0 ≤ 8*(2*(C*ε)) := by positivity
  have q : 0 ≤ 2*(C*ε) := by positivity
  have t := fun i => Crest.moves (Narrow.match_lift (match_lift h z) q i)
  have e := Narrow.lifted q (lifted z g)
  rw [show 64*C*ε = 4*(8*(2*(C*ε))) by ring]
  refine ⟨_,_,Crest.mirrors t w,?_⟩
  intro i
  have l := Crest.recover t e w i
  rw [Crest.Bound,Nat.cast_ofNat] at l
  rwa [← mul_assoc,show (1024:ℝ)*4 = 4096 by norm_num]

theorem read_witness (s : Trial c T ε) (p : Reading c C) (ht : size T = 1)
    (hε : 256*ε ≤ 1) {θ : ℝ} (hθ : 0 ≤ θ) (g : 8192*(C*ε) ≤ θ) :
    Witness θ := by
  obtain ⟨u,v,h,f⟩ := p s
  have z : 1/8 ≤ size (Narrow.state (state s.Z)) :=
    (s.frame.origin ht hε).trans (le_trans (state_ge _) (Narrow.state_ge _))
  have w : 0 < size (Narrow.state (state s.Z)) := by linarith only [z]
  let a : ℂ := ((size (Narrow.state (state s.Z)))⁻¹ : ℝ)
  have j : ‖a‖ = (size (Narrow.state (state s.Z)))⁻¹ := by
    rw [show a = (((size (Narrow.state (state s.Z)))⁻¹ : ℝ) : ℂ) from rfl, Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr w)]
  have l : ‖a‖ ≤ 8 := by
    rw [j, inv_le_iff_one_le_mul₀ w]
    linarith only [z]
  have y : ‖a‖ * (1024*(C*ε)) ≤ θ :=
    (mul_le_mul_of_nonneg_left (show 1024*(C*ε) ≤ θ/8 by linarith only [g])
      (norm_nonneg a)).trans (by linarith only [mul_le_mul_of_nonneg_right l hθ])
  refine ⟨_,_,a • Narrow.state (state s.Z),u,v,?_,?_,?_⟩
  · rw [rectHSNorm_smul,j]
    exact inv_mul_cancel₀ w.ne'
  · intro i
    exact ((h i).scale a).mono (by linarith only [y,hθ])
  · intro i
    rw [Matrix.sub_mul]
    exact ((f i).scale a).mono y

theorem read_at (s : Trial c T ε) (hp : Reading c C) (hc : C ≤ 2^b)
    (ht : size T = 1) (hε : ε ≤ tiny (r+(b+13))) : Witness (tiny r) := by
  have u : 256*ε ≤ 1 := by
    rw [show (256:ℝ) = 2^8 by norm_num]
    exact (mul_le_mul_of_nonneg_left hε (by positivity)).trans
      ((tiny_mul (k := 0) (by omega)).trans (tiny_one 0))
  apply read_witness s hp ht u (tiny_pos _).le
  have v := mul_le_mul hc hε s.pos (by positivity)
  apply (mul_le_mul_of_nonneg_left v (show (0:ℝ) ≤ 8192 by norm_num)).trans
  rw [← mul_assoc,show (8192:ℝ) = 2^13 by norm_num,← pow_add]
  exact tiny_mul (by omega)

#print axioms converted
#print axioms read_at

end
end MIPStar.Connes.Arch
