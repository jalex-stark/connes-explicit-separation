module

public import Connes.MuxBlocks
public import Connes.SquareAnti

@[expose] public section
/-! MUX §2. A single measurement can report a four-valued symbol
at any of several positions. Observables read from the same report commute. -/
namespace MIPStar.Connes.Mux
open Square Win Matrix Finset
noncomputable section

structure Meter (α : Type) [Fintype α] (d : ℕ) where
  P : α → M d
  ok : Family P

variable {d : ℕ} {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ]

namespace Meter
variable (p : Meter α d)

theorem proj (a : α) : IsStarProjection (p.P a) :=
  ⟨p.ok.idem a,p.ok.adj a⟩

theorem ext {X Y : M d} (h : ∀ a, X * p.P a = Y * p.P a) : X = Y := by
  have t := sum_congr (s₁:=univ) rfl (fun i _ => h i)
  rwa [← Matrix.mul_sum,← Matrix.mul_sum,p.ok.total,Matrix.mul_one,Matrix.mul_one] at t

def bunch (f : α → β) (b : β) : M d := ∑ a, if f a = b then p.P a else 0

omit [Fintype β] in
theorem bunch_mul (f : α → β) (b : β) (a : α) :
    p.bunch f b * p.P a = if f a = b then p.P a else 0 := by
  classical
  rw [bunch,Finset.sum_mul,sum_eq_single a]
  · split <;> simp [p.ok.idem]
  · intro i _ hi
    split <;> simp [p.ok.orth _ _ hi]
  · simp

omit [Fintype β] in
theorem mul_bunch (f : α → β) (b : β) (a : α) :
    p.P a * p.bunch f b = if f a = b then p.P a else 0 := by
  classical
  rw [bunch,Finset.mul_sum,sum_eq_single a]
  · split <;> simp [p.ok.idem]
  · intro i _ hi
    split <;> simp [p.ok.orth _ _ hi.symm]
  · simp

theorem bunch_ok (f : α → β) : Family (p.bunch f) := by
  constructor
  · intro b
    rw [bunch,conjTranspose_sum]
    refine sum_congr rfl fun a _ => ?_
    split <;> simp [p.ok.adj]
  · intro b
    apply p.ext
    intro a
    rw [Matrix.mul_assoc,bunch_mul]
    split <;> simp_all only [bunch_mul, ite_true, Matrix.mul_zero]
  · intro b c h
    apply p.ext
    intro a
    rw [Matrix.zero_mul,Matrix.mul_assoc,bunch_mul]
    split
    · rename_i k
      rw [bunch_mul,k,ite_eq_right h.symm]
    · rw [Matrix.mul_zero]
  · unfold bunch
    rw [Finset.sum_comm]
    simpa using p.ok.total

def post (f : α → β) : Meter β d := ⟨p.bunch f,p.bunch_ok f⟩

def obs (f : α → I) : Obs d :=
  let h := p.bunch_ok f
  ⟨p.bunch f,h.adj,h.idem,h.orth,h.total⟩

theorem obs_at (f : α → I) (v : I → ℂ) (a : α) :
    (p.obs f).eval v * p.P a = v (f a) • p.P a := by
  change (∑ i, v i • p.bunch f i) * p.P a = _
  rw [Finset.sum_mul,sum_eq_single (f a)]
  · rw [smul_mul_assoc,bunch_mul,ite_eq_left rfl]
  · intro i _ hi
    rw [smul_mul_assoc,bunch_mul,ite_eq_right hi.symm,smul_zero]
  · simp

theorem at_obs (f : α → I) (v : I → ℂ) (a : α) :
    p.P a * (p.obs f).eval v = v (f a) • p.P a := by
  change p.P a * (∑ i, v i • p.bunch f i) = _
  rw [Finset.mul_sum,sum_eq_single (f a)]
  · rw [mul_smul_comm,mul_bunch,ite_eq_left rfl]
  · intro i _ hi
    rw [mul_smul_comm,mul_bunch,ite_eq_right hi.symm,smul_zero]
  · simp

theorem commute (f g : α → I) (u v : Bits) :
    (p.obs f).spin u * (p.obs g).spin v = (p.obs g).spin v * (p.obs f).spin u := by
  apply Subtype.ext
  change (p.obs f).eval (fun i => pm (u i)) * (p.obs g).eval (fun i => pm (v i)) =
    (p.obs g).eval (fun i => pm (v i)) * (p.obs f).eval (fun i => pm (u i))
  apply p.ext
  intro a
  rw [Matrix.mul_assoc,Matrix.mul_assoc,obs_at,obs_at,Matrix.mul_smul,Matrix.mul_smul,
    obs_at,obs_at,smul_smul,smul_smul,mul_comm]

#print axioms bunch_ok
#print axioms commute
end Meter
end
end MIPStar.Connes.Mux
