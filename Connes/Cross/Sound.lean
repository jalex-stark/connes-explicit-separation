module

public import Connes.Cross.Apply
public import Connes.Arch.Read
public import Connes.ClipSound
public import Connes.Pack.Perfect
public import Connes.Sync.Main

@[expose] public section
/-! Score bound for a ternary game extended by recoverable questions. -/
namespace MIPStar.Connes.Cross

open Matrix ThomGame.Analysis Square Clip Crown
noncomputable section
variable {w l l' n m t r b j : ℕ}
  {s : Scheme l w} {s' : Scheme l' w} {f : Fin w → Probe l}
  {f' : Fin w → Probe (l+l')} {u : Guide (l+l') w n m}
  {p : Wire.Plan n w} {c : Board n m} {C : ℝ}

def budget (t : ℕ) := 2^t - 1

/-- A certificate provides the extra rows on the same state. -/
def Completes (s : Scheme l w) (s' : Scheme l' w) (t : ℕ) : Prop :=
  ∀ {d k : ℕ} {T : Rect d k} {Q : Clip.Bits w k} {δ : ℝ} (g : Registers T Q δ),
    Verified g s → ∀ i, Made g (budget t) (s' i)

def width (t : ℕ) := 27+t

theorem price_width (δ : ℝ) (t : ℕ) :
    512*price δ (budget t) = 2^(width t)*δ := by
  have h : 1 ≤ (2:ℕ)^t := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have e : (budget t:ℝ)+1 = 2^t := by exact_mod_cast Nat.sub_add_cancel h
  rw [price,e,width,pow_add _ 27,show (2:ℝ)^27 = 134217728 by norm_num]
  ring

theorem extend (h : Completes s s' t) (v : supplied s f = true)
    {d k : ℕ} {T : Rect d k} {Q : Clip.Bits w k} {X : Fin l → Obs d}
    (y : Raw T Q X s (tiny (r+width t))) :
    ∃ Z, Raw T Q Z (Fin.append s s') (tiny r) := by
  obtain ⟨g⟩ := exists_registers (tiny_pos _).le y v
  have f := of_raw g y
  have z : ∀ i, Made g (budget t) (Fin.append s s' i) := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro x
      rw [Fin.append_left]
      exact f.original x (budget t)
    · intro x
      rw [Fin.append_right]
      exact h g f x
  unfold Made at z
  choose Z a using z
  refine ⟨Z,fun i => (a i).mono ?_⟩
  rw [price_width]
  exact tiny_mul le_rfl

def bits (r b j t : ℕ) := (r+(b+13)+21+width t)*2+j

theorem sound (h : Completes s s' t) (v : supplied s f = true)
    (v' : supplied (Fin.append s s') f' = true) (z : permits (Fin.append s s') u = true)
    (e : enough (Fin.append s s') u c p = true) (a : Wire.usable c = true)
    (hp : Arch.Reading c C) (hc : C ≤ 2^b) (hw : (rules s).length ≤ 2^j)
    (g : ¬ Witness (tiny r)) : (game s).qValue ≤ 1 - tiny (bits r b j t) := by
  apply (spec s).played.qValue_le (sub_nonneg.mpr (tiny_one _))
  intro ι κ _ _ _ _ S
  by_contra! q
  obtain ⟨d,k,T,Q,X,ht,y⟩ := from_loss (a := r+(b+13)+21+width t) S hw
    (sub_le_comm.mp q.le)
  obtain ⟨Y,m⟩ := extend h v y
  obtain ⟨w⟩ := bridge (tiny_pos _).le m v' z e
  obtain ⟨d',k',Z,hz,⟨q⟩⟩ := Wire.simulation w ht a
  apply g (Arch.read_at q hp hc hz _)
  rw [← mul_assoc _ 640,← mul_assoc _ (3*640),← mul_assoc _ (25*(3*640))]
  exact (mul_le_mul_of_nonneg_right (show (32:ℝ)*(25*(3*640)) ≤ 2^21 by norm_num)
    (tiny_pos _).le).trans (tiny_mul (by omega))

#print axioms sound

end
end MIPStar.Connes.Cross
