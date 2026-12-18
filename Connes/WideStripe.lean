module

public import Connes.NineGate
public import Connes.NineBob

@[expose] public section
/-! DUO §1. All outcomes of a column, on the two corners it selects. -/
namespace MIPStar.Connes.Wide
open Square Matrix ThomGame.Analysis
open Win (sign colsign gray side ends)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε : ℝ}

def lo (j : J) (b : I) := (ends j (side (some j) b)).1
def hi (j : J) (b : I) := (ends j (side (some j) b)).2

theorem ne : ∀ j b, lo j b ≠ hi j b := by decide
theorem jump : ∀ j b, plus (move j) (lo j b) = hi j b := by decide
theorem backjump : ∀ j b, plus (move j) (hi j b) = lo j b := by decide
theorem low_bit : ∀ j b, ch (lo j b) j = sign b 0 := by decide
theorem locate : ∀ x : I, ∀ j b, sign x j = colsign b j 0 →
    gray x = lo j b ∨ gray x = hi j b := by decide

def band (q : Obs k) (b : I) := q.pick fun a => decide (sign a 0 = sign b 0)

theorem holds (q : Obs k) (b : I) : band q b * q.P b = q.P b := by
  rw [band,Obs.pick,Obs.at_right]
  simp [bit]

variable (g : Magic T ε)

theorem pair_band (j : J) (b : I) :
    Close ε (g.atC (lo j b) + g.atC (hi j b)) (T * band (g.q j) b) := by
  have t : Close ε ((g.p 0).pick (together (lo j b) (hi j b))*T)
      (T*band (g.q j) b) := by
    apply Square.select g.pos
    intro a v u
    apply g.test
    intro k
    exact u ((by decide : ∀ (j : J) (a b v : I), sign a j = colsign v j 0 →
      together (lo j b) (hi j b) a = decide (sign v 0 = sign b 0)) j a b v k)
  rw [Obs.split_pair _ (ne j b),Matrix.add_mul] at t
  exact t

theorem on_band (j : J) (b : I) :
    Close ε (g.atC (lo j b)) (g.atC (lo j b) * band (g.q j) b) := by
  have t := (pair_band g j b).lproj ((g.p 0).Eproj (lo j b))
  unfold Magic.atC at *
  rw [Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,((g.p 0).Eproj _).isIdempotentElem.eq,
    Obs.Eorth _ (ne j b),Matrix.zero_mul,add_zero] at t
  exact t

theorem band_sum (q : Obs k) (b : I) :
    (2:ℂ) • q.P b = band q b + pm (sign b 1) • (band q b * (q.row 1).val) := by
  apply q.ext
  intro a
  have w : (q.row 1).val * q.P a = pm (sign a 1) • q.P a := q.at_right (fun i => pm (sign i 1)) a
  rw [smul_mul_assoc,add_mul,smul_mul_assoc,mul_assoc,w,mul_smul_comm,band,Obs.pick,
    Obs.at_right,smul_smul,smul_smul]
  by_cases t : b=a
  · subst a
    rw [q.ok.idem]
    cases k : sign b 1 <;> simp [bit,pm,two_smul]
  rw [q.ok.orth _ _ t,smul_zero]
  by_cases e : sign a 0 = sign b 0
  · have c : sign b 1 ≠ sign a 1 :=
      (by decide : ∀ a b : I, sign a 0 = sign b 0 →
        b ≠ a → sign b 1 ≠ sign a 1) a b e t
    cases z : sign a 1 <;> cases y : sign b 1 <;> simp [e,z,y,pm,bit] at c ⊢
  · simp [e,bit]

#print axioms pair_band
#print axioms band_sum
end
end MIPStar.Connes.Wide
