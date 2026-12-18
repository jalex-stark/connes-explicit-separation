module

public import Connes.ShortWalk.Moment
public import Connes.SignWalk.Correct
public import Connes.SignWalk.Signed

@[expose] public section
/-! The common β bill grows with the chosen inverse-word radius.
No requirement on the physical tuple is introduced here. -/
namespace MIPStar.Connes.SignWalk
open ShortWalk (power reach moment Tested second_moment)
open Crown ThomGame.Analysis ConnesALT ConnesRound ConnesSeven Matrix
open WordPush (word Inputs)
open Terminal (Profile Regular)
open scoped Matrix.Norms.L2Operator
noncomputable section

def edit (p : Profile) := 513*p.energy
def frame (p : Profile) := 1840*p.energy + p.distance
def single (p : Profile) := 793*p.energy + p.distance

def backSq (k : ℕ) (p : Profile) :=
  17/8*(single p)^2 + moment k p (edit p) (frame p)

structure Budget (k : ℕ) (p : Profile) (a : ℝ) (L : ℝ := 49/100) : Prop extends Direct.Admissible p where
  cap : p.factor ≤ 256
  pos : 0 ≤ a
  lift : backSq k p ≤ a^2
  bound : 5*p.energy + 2*(p.price*(3*tiny 15) + 513*p.energy+p.distance + 2*a + 24*p.energy) ≤ L

variable {p : Profile} {d : ℕ} [NeZero d] {H : Fin 5 → UnitaryMatrix d}
    {G : Fin 9 → UnitaryMatrix d} {A D : StarSubalgebra ℂ (CMatrix d)} {a L : ℝ} {k : ℕ}

variable {β : ℝ} (hp : Budget k p a L) (hs : β ≤ tiny (8+power k)*p.energy) (hb : 0 ≤ β)
include hp hs

theorem shift : β ≤ (1/2)^24*p.energy :=
  hs.trans (mul_le_mul_of_nonneg_right (tiny_anti (by unfold power;omega)) hp.energy.le)

include hb

omit hp in
theorem bill {n : ℕ} (hn : n ≤ reach k) :
    (n:ℝ)*β ≤ (1/2)^8*p.energy + β := by
  have ht : (n:ℝ) ≤ 2^power k+1 := by unfold reach at hn; exact_mod_cast hn
  have h := mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ 2^power k)
  rw [←mul_assoc,tiny_shift] at h
  rw [show (1/2:ℝ)^8 = tiny 8 from rfl]
  linarith only [h,mul_le_mul_of_nonneg_right ht hb]

theorem error_le {n : ℕ} (hn : n ≤ reach k) :
    512*p.energy+(2+6*n)*β ≤ edit p := by
  unfold edit
  linarith only [bill hs hb hn,shift hp hs,hp.energy]

theorem frame_le {n : ℕ} (hn : n ≤ reach k) :
    2*edit p + (256*p.energy+(1+10369*n)*β) +
      (p.price*(5*β+12*β) + (512*p.energy+2*β) + p.distance) ≤ frame p := by
  have c : p.price ≤ 128 := by unfold Profile.price; linarith only [hp.cap]
  have := hp.energy
  have g := mul_le_mul_of_nonneg_right c (show 0 ≤ 5*β+12*β by positivity)
  unfold edit frame
  linarith only [bill hs hb hn,shift hp hs,hp.energy,g]

theorem single_le :
    2*(12*p.energy) + (256*p.energy+(1+10369*([0] : List (Fin 9)).length)*β) +
      (p.price*(5*β+12*β) + (512*p.energy+2*β) + p.distance) ≤ single p := by
  have c : p.price ≤ 128 := by unfold Profile.price; linarith only [hp.cap]
  have := hp.energy
  have g := mul_le_mul_of_nonneg_right c (show 0 ≤ 5*β+12*β by positivity)
  norm_num [single]
  linarith only [shift hp hs,hp.energy,g]

theorem tested (t : Inputs H G β) (u : Regular p H A) (v : Regular p G D) :
    Tested k A D G (edit p) (frame p) := by
  intro w hw
  obtain ⟨z,hz,he⟩ := correct hp.toAdmissible t v w
  have hn := he.mono (error_le hp hs hb hw)
  exact ⟨z,hz,hn,signed hp.toAdmissible t u v w hn (frame_le hp hs hb hw)⟩

end
end MIPStar.Connes.SignWalk
