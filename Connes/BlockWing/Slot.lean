module

public import Connes.Prism.Panel
public import Connes.Taper.Combine

@[expose] public section
/-! A conditional slot tagged by an already available sign is an
approximate positive eigenspace on the state, from both sides. -/
namespace MIPStar.Connes.BlockWing

open Matrix ThomGame.Analysis Square Trit Clip MIPStar.Connes.Cross Prism
noncomputable section
variable {d k w : ℕ} {T : Rect d k} {δ : ℝ}
  {Q : Clip.Bits w k} {g : Registers T Q δ}
  {A : M k} {F G : M d} {q : Pin w} {B : U d}

structure Slot (T : Rect d k) (F : M d) (δ : ℝ) : Prop where
  proj : IsStarProjection F
  mirror : ∃ R : M k, IsStarProjection R ∧ Square.Close (32*δ) (F*T) (T*R)

structure Aligned (T : Rect d k) (F : M d) (B : U d) (δ : ℝ) : Prop extends Slot T F δ where
  front : Square.Close (1120*δ) (L B (F*T)) (F*T)
  back : Square.Close (82*δ) (F * L B T) (F*T)

theorem read_flip (Q : Clip.Bits w k) (q : Pin w) :
    Clip.read Q (flip q) = 1-Clip.read Q q := pick_other _ _

theorem aligned (g : Registers T Q δ) (q : Pin w) (h : Port T (Clip.read Q q) F G δ) :
    Aligned T F (g.u q) δ := by
  obtain ⟨R,r,b⟩ := h.first
  have u : 0 ≤ 40*δ := mul_nonneg (by norm_num) g.nonneg
  have v : 32*δ ≤ 40*δ := by linarith only [g.nonneg]
  have o := g.agree (flip q)
  rw [read_flip] at o
  have z := o.rproj (Clip.proj Q q)
  rw [Matrix.mul_assoc T,Matrix.sub_mul,Matrix.one_mul,
    (Clip.proj Q q).isIdempotentElem.eq,sub_self,Matrix.mul_zero] at z
  have p := Prism.disjoint h.pos (g.left_proj (flip q)) r (Clip.proj Q q).one_sub
    (Clip.proj Q q) u (b.mono v) o (h.on.trans (by linarith only [g.nonneg])) (Wire.of_zero z)
  have y : Square.Close (14*(40*δ)) (F*T) (g.left q*(F*T)) := by
    rw [show g.left (flip q) = 1-g.left q from pick_other _ _,
      Matrix.sub_mul,Matrix.one_mul] at p
    exact p
  have t := (g.agree q).lproj h.pos
  rw [← Matrix.mul_assoc F T] at t
  have a := t.trans (Wire.skip h.on)
  refine ⟨⟨h.pos,h.first⟩,?_,?_⟩
  · have j := Cross.reverse (factor y.symm) (Square.Close.refl (F*T))
    rw [Registers.u,sign_L]
    rw [add_sub_cancel_right] at j
    exact j.mono (by linarith)
  · have j := Cross.reverse (factor a) (Square.Close.refl (F*T))
    rw [Registers.u,sign_L,Matrix.mul_sub,Matrix.mul_add]
    rw [add_sub_cancel_right] at j
    exact j.mono (by linarith)

#print axioms aligned
end
end MIPStar.Connes.BlockWing
