import Connes.Phase3Obstruction.MercurySigns

/-!
Keep the two profiles of TwinBudget. Price the full algebra via
the preliminary cycle and keep the marked tolerance explicit.
-/
namespace MIPStar.Connes.Phase3Obstruction.Mercury
open ShortWalk (power reach Tested)
open Crown AltPort ConnesALT ConnesRound ConnesSeven Matrix
open WordPush (word Inputs)
open Terminal (Profile Regular)
open scoped Matrix.Norms.L2Operator
noncomputable section

open SignWalk (bill)

def edit (p : Profile) := 101*p.energy

def frame (p₀ p : Profile) := 350*p.energy + 256*p₀.energy + p₀.distance
def single (p₀ p : Profile) := 125*p.energy + 256*p₀.energy + p₀.distance

def backSq (k : ℕ) (p₀ p : Profile) :=
  17/8*(single p₀ p)^2 + moment k p (edit p) (frame p₀ p)

structure Budget (k ζ : ℕ) (p₀ p : Profile) (a L : ℝ) : Prop where
  lamps : Direct.Admissible p₀
  full : Direct.Admissible p
  cap : p.factor ≤ 256
  lamps_cap : p₀.factor ≤ 256
  pos : 0 ≤ a
  lift : backSq k p₀ p ≤ a^2
  bound : 5*p₀.energy +
    2*(p₀.price*(3*tiny ζ) + 101*p.energy + p₀.distance + 17/12*a + 24*p.energy) ≤ L

variable {p₀ p : Profile} {d : ℕ} [NeZero d] {H : Fin 5 → UnitaryMatrix d}
    {G : Fin 9 → UnitaryMatrix d} {A D : StarSubalgebra ℂ (CMatrix d)} {a L : ℝ} {k ζ : ℕ}

variable {β : ℝ} (hp : Budget k ζ p₀ p a L) (hs : β ≤ tiny (8+power k)*p.energy) (hb : 0 ≤ β)
include hp hs

theorem shift : β ≤ (1/2)^24*p.energy :=
  hs.trans (mul_le_mul_of_nonneg_right (tiny_anti (by unfold power;omega)) hp.full.energy.le)

include hb

theorem error_le {n : ℕ} (hn : n ≤ reach k) :
    100*p.energy+(2+6*n)*β ≤ edit p := by
  unfold edit
  linarith only [bill hs hb hn,shift hp hs,hp.full.energy]

theorem frame_le {n : ℕ} (hn : n ≤ reach k) :
    2*edit p + (256*p₀.energy+(1+10369*n)*β) +
      (p₀.price*(5*β+12*β) + (100*p.energy+2*β) + p₀.distance) ≤ frame p₀ p := by
  have c : p₀.price ≤ 128 := by unfold Profile.price; linarith only [hp.lamps_cap]
  have := hp.full.energy
  have g := mul_le_mul_of_nonneg_right c (show 0 ≤ 5*β+12*β by positivity)
  unfold edit frame
  linarith only [bill hs hb hn,shift hp hs,hp.full.energy,g]

theorem single_le :
    2*(12*p.energy) + (256*p₀.energy+(1+10369*([0] : List (Fin 9)).length)*β) +
      (p₀.price*(5*β+12*β) + (100*p.energy+2*β) + p₀.distance) ≤ single p₀ p := by
  have c : p₀.price ≤ 128 := by unfold Profile.price; linarith only [hp.lamps_cap]
  have := hp.full.energy
  have g := mul_le_mul_of_nonneg_right c (show 0 ≤ 5*β+12*β by positivity)
  norm_num [single]
  linarith only [shift hp hs,hp.full.energy,g]

theorem tested (warm : Prepared G β) (t : Inputs H G β) (u : Regular p₀ H A) (v : Regular p G D) :
    Tested k A D G (edit p) (frame p₀ p) := by
  intro w hw
  obtain ⟨z,hz,he⟩ := correct warm hp.full t v w
  have hn := he.mono (error_le hp hs hb hw)
  exact ⟨z,hz,hn,signed warm hp.lamps hp.full t u v w hn (frame_le hp hs hb hw)⟩

#print axioms tested

end
end MIPStar.Connes.Phase3Obstruction.Mercury
