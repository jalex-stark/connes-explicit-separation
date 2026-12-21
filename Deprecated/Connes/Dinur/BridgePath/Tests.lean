import Connes.Dinur.BridgePath.Normalize
import Deprecated.Connes.Dinur.BridgePath.Extension

/-! The canonical whole-character equality predicates, including every
point of each labelled space, prior to the sampling restriction. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgePath
open MIPStar.Connes.Dinur.Bridge

def disagree {X : Type} (f g : X → Bool) : Bool := by
  classical
  exact decide (f ≠ g)

theorem equal_of_pass {X : Type} {f g : X → Bool} (h : disagree f g = false)
    (x : X) : f x = g x := by
  classical
  have he : f = g := by simpa [disagree] using h
  exact congrFun he x

variable {L R J U V A B : Type} [Fintype L] [Fintype R] [Fintype J]
  [Fintype U] [Fintype V] [AddGroup U] [AddGroup V]
  {ν : Law L R} {D : Source J U} {H : Twist U}

namespace Geometry
variable (G : Geometry ν D H V) (C : Grid L U V A B)

def tests : Tests L A B where
  c11 a b := disagree (C.a a).bit (C.a' b).bit
  c12 a b := disagree (C.b a).bit (C.b' b).bit
  c13 a b := disagree (fun u => (C.a a).bit u ^^ (C.b a).bit u) (C.e' b).bit
  c21 a b := disagree (C.c a).bit (C.c' b).bit
  c22 a b := disagree (C.d a).bit (C.d' b).bit
  c23 a b := disagree (fun w => (C.c a).bit w ^^ (C.d a).bit w) (C.f' b).bit
  c31 l a b := disagree (C.g l a).bit
    (fun v => (C.a' b).bit (G.left l v) ^^ (C.c' b).bit (G.right l v))
  c32 l a b := disagree (C.h l a).bit
    (fun v => (C.b' b).bit (G.left l v) ^^ (C.d' b).bit (G.right l v))
  c33 l a b := disagree (fun v => (C.g l a).bit v ^^ (C.h l a).bit v)
    (fun v => H.bit (G.left l v) (G.right l v) ^^
      ((C.e' b).bit (G.left l v) ^^ (C.f' b).bit (G.right l v)))

theorem passes : Agrees (G.sample C) (G.tests C) := by
  constructor
  · exact fun _ _ h z => equal_of_pass h (G.u z)
  · exact fun _ _ h z => equal_of_pass h (G.u z)
  · exact fun _ _ h z => equal_of_pass h (G.u z)
  · exact fun _ _ h z => equal_of_pass h (G.w z)
  · exact fun _ _ h z => equal_of_pass h (G.w z)
  · exact fun _ _ h z => equal_of_pass h (G.w z)
  · exact fun l _ _ h r => equal_of_pass h (G.embed l r)
  · exact fun l _ _ h r => equal_of_pass h (G.embed l r)
  · exact fun l _ _ h r => equal_of_pass h (G.embed l r)

end Geometry
end MIPStar.Connes.Dinur.BridgePath
