import Connes.Dinur.BridgePath.Path
import Connes.Dinur.BridgePath.Source

/-! One common coordinate space V for the labelled spaces S. The character
outcomes may be arbitrary functions of the underlying answers. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgePath
open Finset

structure Character (U : Type) [AddGroup U] where
  bit : U → Bool
  add : Parity bit

structure Twist (U : Type) [AddGroup U] where
  bit : U → U → Bool
  left : ∀ w, Parity (fun u => bit u w)
  right : ∀ u, Parity (bit u)

structure Grid (L U V A B : Type) [AddGroup U] [AddGroup V] where
  a : A → Character U
  b : A → Character U
  c : A → Character U
  d : A → Character U
  g : L → A → Character V
  h : L → A → Character V
  a' : B → Character U
  b' : B → Character U
  c' : B → Character U
  d' : B → Character U
  e' : B → Character U
  f' : B → Character U

variable {J L R U V A B : Type} [AddGroup U] [AddGroup V]

/-- The question codes and the twist. Only the bottom-row parities need
the label and the residual point. -/
def Grid.mask (C : Grid L U V A B) (H : Twist U) (u w : U) (g h : A → Bool) : Mask A B :=
  ⟨fun a => (C.a a).bit u, fun a => (C.b a).bit u,
   fun a => (C.c a).bit w, fun a => (C.d a).bit w, g, h,
   (fun b => (C.a' b).bit u), (fun b => (C.b' b).bit u),
   (fun b => (C.c' b).bit w), (fun b => (C.d' b).bit w),
   (fun b => (C.e' b).bit u), (fun b => (C.f' b).bit w), H.bit u w⟩

/-- Endpoints on the complete cube ignore the bottom row entirely. -/
def Grid.cube (C : Grid L U V A B) (H : Twist U) (u w : U) : Mask A B :=
  C.mask H u w (fun _ => false) (fun _ => false)

def Grid.swap (C : Grid L U V A B) : Grid L U V A B :=
  ⟨C.b, C.a, C.d, C.c, C.h, C.g, C.b', C.a', C.d', C.c', C.e', C.f'⟩

variable [Fintype J] [Fintype L] [Fintype R] [Fintype U] [Fintype V]

/-- Classical geometry of the label sampler. Each label admits an additive
parameterization of S, with at least 3/4 of its points retained. The final
field is the equality of laws on (u,w), with no requirements on answers. -/
structure Geometry (ν : Law L R) (D : Source J U) (H : Twist U)
    (V : Type) [Fintype V] [AddGroup V] where
  left : L → V →+ U
  right : L → V →+ U
  symmetric : ∀ l x y, H.bit (left l x) (right l y) = H.bit (left l y) (right l x)
  embed : L → R ↪ V
  size : 3 * Fintype.card V ≤ 4 * Fintype.card R
  residual : ∀ l, ν.μ l = unif
  law : ∀ F : U → U → ℝ,
    (∑ z : L × R, ν.weight z * F (left z.1 (embed z.1 z.2)) (right z.1 (embed z.1 z.2))) =
      ∑ w, unif w * (∑ u, D.p u * F u w)

namespace Geometry
variable {ν : Law L R} {D : Source J U} {H : Twist U} (G : Geometry ν D H V)

def u (z : L × R) : U := G.left z.1 (G.embed z.1 z.2)
def w (z : L × R) : U := G.right z.1 (G.embed z.1 z.2)

def sample (C : Grid L U V A B) (z : L × R) : Mask A B :=
  C.mask H (G.u z) (G.w z)
    (fun a => (C.g z.1 a).bit (G.embed z.1 z.2))
    (fun a => (C.h z.1 a).bit (G.embed z.1 z.2))

theorem sample_swap (C : Grid L U V A B) (z : L × R) :
    G.sample C.swap z = (G.sample C z).swap := rfl

theorem twist_parity (l : L) :
    Parity (fun v => H.bit (G.left l v) (G.right l v)) := by
  intro x y
  have add (a b c : U) : H.bit (a+b) c = (H.bit a c ^^ H.bit b c) := H.left c a b
  simp only [map_add, add, H.right _ _ _, G.symmetric l y x]
  cases H.bit (G.left l x) (G.right l x) <;>
    cases H.bit (G.left l x) (G.right l y) <;>
    cases H.bit (G.left l y) (G.right l y) <;> rfl

theorem freq_u (f : U → Bool) :
    freq ν.weight (fun z => f (G.u z)) = freq D.p f := by
  have h := G.law (fun u _ => if f u then 1 else 0)
  simpa only [freq, u, mul_ite, mul_zero, mul_one, ← Finset.sum_mul,
    unif_total U, one_mul] using h

theorem freq_w [Nonempty J] (f : U → Bool) :
    freq ν.weight (fun z => f (G.w z)) = freq unif f := by
  have h := G.law (fun _ w => if f w then 1 else 0)
  simp only [← Finset.sum_mul, D.total, one_mul] at h
  simpa only [freq, w, mul_ite, mul_zero, mul_one] using h

end Geometry
#print axioms Geometry.twist_parity
end MIPStar.Connes.Dinur.BridgePath
