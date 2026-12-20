import Connes.Dinur.BridgePath.Geometry

/-! The sign bounds used by §6 follow from mask geometry and agreement
of the whole characters on successful comparisons. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgePath

variable {L R J U V A B : Type}

/-- Passing a comparison forces the corresponding signs to agree. This
allows a finer equality predicate on the original answer alphabet. -/
structure Agrees (M : L × R → Mask A B) (T : Tests L A B) : Prop where
  c11 : ∀ a b, T.c11 a b = false → ∀ z, (M z).a a = (M z).a' b
  c12 : ∀ a b, T.c12 a b = false → ∀ z, (M z).b a = (M z).b' b
  c13 : ∀ a b, T.c13 a b = false → ∀ z, (M z).e a = (M z).e' b
  c21 : ∀ a b, T.c21 a b = false → ∀ z, (M z).c a = (M z).c' b
  c22 : ∀ a b, T.c22 a b = false → ∀ z, (M z).d a = (M z).d' b
  c23 : ∀ a b, T.c23 a b = false → ∀ z, (M z).f a = (M z).f' b
  c31 : ∀ l a b, T.c31 l a b = false → ∀ r, (M (l,r)).g a = (M (l,r)).g' b
  c32 : ∀ l a b, T.c32 l a b = false → ∀ r, (M (l,r)).h a = (M (l,r)).h' b
  c33 : ∀ l a b, T.c33 l a b = false → ∀ r, (M (l,r)).i a = (M (l,r)).i' b

variable [Fintype L] [Fintype R] [Fintype J] [Fintype U] [Fintype V]
  [AddGroup U] [AddGroup V] {ν : Law L R} {D : Source J U} {H : Twist U}

namespace Geometry
variable (G : Geometry ν D H V)

theorem residual_cap (l : L) {f : V → Bool} (hf : Parity f) :
    freq (ν.μ l) (fun r => f (G.embed l r)) ≤ 2/3 := by
  haveI : Nonempty R := by
    by_contra h
    letI : IsEmpty R := not_nonempty_iff.mp h
    have hs := ν.μsum l
    simp at hs
  rw [G.residual]
  exact parity_restrict _ G.size hf

theorem caps [Nonempty J] {C : Grid L U V A B} {T : Tests L A B}
    (h : Agrees (G.sample C) T) : Caps ν (G.sample C) T := by
  have top {f : U → Bool} (hf : Parity f) :
      freq ν.weight (fun z => f (G.u z)) ≤ 2/3 := by
    rw [G.freq_u]
    exact D.upper hf
  have middle {f : U → Bool} (hf : Parity f) :
      freq ν.weight (fun z => f (G.w z)) ≤ 1/2 := by
    rw [G.freq_w]
    exact parity_le_half hf
  constructor
  · refine SignBound.of_success h.c11 fun a b => ?_
    exact top ((C.a a).add.xor (C.a' b).add)
  · refine SignBound.of_success h.c12 fun a b => ?_
    exact top ((C.b a).add.xor (C.b' b).add)
  · refine SignBound.of_success h.c13 fun a b => ?_
    exact top (((C.a a).add.xor (C.b a).add).xor (C.e' b).add)
  · refine SignBound.of_success h.c21 fun a b => ?_
    exact middle ((C.c a).add.xor (C.c' b).add)
  · refine SignBound.of_success h.c22 fun a b => ?_
    exact middle ((C.d a).add.xor (C.d' b).add)
  · refine SignBound.of_success h.c23 fun a b => ?_
    exact middle (((C.c a).add.xor (C.d a).add).xor (C.f' b).add)
  · intro l
    refine SignBound.of_success (h.c31 l) fun a b => ?_
    exact G.residual_cap l ((C.g l a).add.xor
      (((C.a' b).add.comp (G.left l)).xor ((C.c' b).add.comp (G.right l))))
  · intro l
    refine SignBound.of_success (h.c32 l) fun a b => ?_
    exact G.residual_cap l ((C.h l a).add.xor
      (((C.b' b).add.comp (G.left l)).xor ((C.d' b).add.comp (G.right l))))
  · intro l
    refine SignBound.of_success (h.c33 l) fun a b => ?_
    exact G.residual_cap l (((C.g l a).add.xor (C.h l a).add).xor
      ((G.twist_parity l).xor
        (((C.e' b).add.comp (G.left l)).xor ((C.f' b).add.comp (G.right l)))))

end Geometry

#print axioms Geometry.caps
end MIPStar.Connes.Dinur.BridgePath
