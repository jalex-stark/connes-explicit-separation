module

public import Connes.NineGate
public import Connes.NineBob
public import Connes.MuxTrace

@[expose] public section
/-! NINE §3. Composition, intersection and conjugation of finite
measurements, for arbitrary finite answer alphabets. -/
namespace MIPStar.Connes.Nine
open Square Matrix ThomGame.Analysis Finset
open Mux (Meter)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε : ℝ}
    {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ]

theorem twice (p : Meter α d) (f : α → β) (g : β → γ) (z : γ) :
    ((p.post f).post g).P z = (p.post (g ∘ f)).P z := by
  apply p.ext
  intro a
  change (∑ b, if g b = z then p.bunch f b else 0) * p.P a = p.bunch (g ∘ f) z * p.P a
  rw [Meter.bunch_mul,Finset.sum_mul,sum_eq_single (f a)]
  · simp only [Function.comp_apply]
    split <;> simp [Meter.bunch_mul]
  · intro b _ h
    split <;> simp [Meter.bunch_mul,h.symm]
  · simp

theorem both (p : Meter α d) (f : α → β) (g : α → γ) (v : β) (w : γ) :
    (p.post f).P v * (p.post g).P w = (p.post (fun a => (f a,g a))).P (v,w) := by
  apply p.ext
  intro a
  change p.bunch f v * p.bunch g w * p.P a = p.bunch _ _ * p.P a
  by_cases hv : f a=v <;> by_cases hw : g a=w <;>
    simp [mul_assoc,Meter.bunch_mul,hv,hw]

def pull (p : Meter α d) (u : U d) : Meter α d where
  P a := u.valᴴ * p.P a * u.val
  ok := by
    have tu : u.val * u.valᴴ = 1 := u.prop.2
    have ut : u.valᴴ * u.val = 1 := u.prop.1
    have e (a b) : u.valᴴ*p.P a*u.val*(u.valᴴ*p.P b*u.val) =
        u.valᴴ*(p.P a*p.P b)*u.val := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc u.val u.valᴴ,tu,Matrix.one_mul]
    constructor
    · intro a
      rw [conjTranspose_mul,conjTranspose_mul,p.ok.adj,conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    · intro a
      rw [e,p.ok.idem]
    · intro a b hab
      rw [e,p.ok.orth _ _ hab,Matrix.mul_zero,Matrix.zero_mul]
    · rw [← Matrix.sum_mul,← Matrix.mul_sum,p.ok.total,Matrix.mul_one,ut]

theorem read_pull (p : Meter α d) (u : U d) (f : α → β) (z : β) :
    ((pull p u).post f).P z = (pull (p.post f) u).P z := by
  simp only [pull,Meter.post,Meter.bunch,Finset.mul_sum,Finset.sum_mul]
  refine sum_congr rfl fun a _ => ?_
  split <;> simp

omit [DecidableEq β] in
theorem size_pull (p : Meter α d) (q : Meter β k) (u : U d) (v : U k)
    (a : α) (b : β) (S : Rect d k) :
    size ((pull p u).P a * S * (pull q v⁻¹).P b) =
      size (p.P a * (u.val * S * v.val) * q.P b) := by
  have t : (pull p u).P a * S * (pull q v⁻¹).P b =
      (u⁻¹).val * (p.P a * (u.val*S*v.val) * q.P b) * (v⁻¹).val := by
    change u.valᴴ*p.P a*u.val*S*(v.valᴴᴴ*q.P b*v.valᴴ) =
      u.valᴴ*(p.P a*(u.val*S*v.val)*q.P b)*v.valᴴ
    simp only [conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [t,size,rectHSNorm_mul_unitary,rectHSNorm_unitary_mul]

#print axioms twice
#print axioms size_pull
end
end MIPStar.Connes.Nine
