module

public import Connes.Twine.Exact
public import Connes.Twine.Model
public import Connes.Sail.Pulse

@[expose] public section
/-! Swap the two roots and the two shear directions by the turn.
Generated from the chosen signed cycles by generate.py. -/
namespace MIPStar.Connes.Twine

open ConnesSeven
open Braid (sign)
noncomputable section

set_option maxHeartbeats 3000000 in
theorem prepared {G : Type} [Group G] (s : Sail.Sign G) (p : Paired s) :
    Nonempty (Solution s.ambient) := by
  obtain ⟨X,h,hz,ha,hr,ht,hb,hp⟩ := p.reduced
  have hs : Fuse.Sign (s.j,(1:G)) :=
    ⟨Prod.ext s.involution (one_mul _),
      fun _ => Prod.ext (s.central _) ((one_mul _).trans (mul_one _).symm)⟩
  have e := transfer_exact _ hs X h hz
  let Y := compact X
  have a : Y 0 = p.a := ha
  have r : Y 1 = (p.r,p.r) := hr
  have t : Y 2 = p.t := ht
  have b : Y 3 = ad p.y p.a := hb
  have d : Y 7 = ck p.t (ad (p.r,p.r) p.t) := hp
  let link (i : Fin 20) := s.pair (Y i)
  let lift (i : Fin 20) := if i = 8 then s.root p.r else link i
  refine ⟨s.image,lift,?_⟩
  constructor
  · change (link 10) * (link 3) * (link 10)⁻¹ * (link 0)⁻¹ = 1
    rw [← map_one s.pair]
    simp only [link,← map_inv,← map_mul]
    exact congrArg s.pair e.c0
  · change (link 10) * (link 4) * (link 10)⁻¹ * (link 3)⁻¹ = 1
    rw [← map_one s.pair]
    simp only [link,← map_inv,← map_mul]
    exact congrArg s.pair e.c1
  · change (link 10) * (link 0) * (link 10)⁻¹ * (link 13)⁻¹ = 1
    rw [← map_one s.pair]
    simp only [link,← map_inv,← map_mul]
    exact congrArg s.pair e.c2
  · change (link 9) * (link 16) * (link 9)⁻¹ * (link 16)⁻¹ = 1
    rw [← map_one s.pair]
    simp only [link,← map_inv,← map_mul]
    exact congrArg s.pair e.c3
  · change (link 1) * (link 4) * (link 1)⁻¹ * (link 5)⁻¹ = 1
    rw [← map_one s.pair]
    simp only [link,← map_inv,← map_mul]
    exact congrArg s.pair e.c4
  · change s.root p.r * s.pair (Y 3) * (s.root p.r)⁻¹ * s.pair (Y 0) = 1
    rw [a,b,p.twist,inv_mul_cancel]
  · change (link 4) * (link 13) * (link 4)⁻¹ * (link 13)⁻¹ = 1
    rw [← map_one s.pair]
    simp only [link,← map_inv,← map_mul]
    exact congrArg s.pair e.c6
  · change (link 16) * (link 16) * (link 16) * (link 0) = 1
    rw [← map_one s.pair]
    simp only [link,← map_mul]
    exact congrArg s.pair e.c7
  · change (link 0)⁻¹ * (link 0)⁻¹ * (link 0)⁻¹ * (link 17)⁻¹ = 1
    rw [← map_one s.pair]
    simp only [link,← map_inv,← map_mul]
    exact congrArg s.pair e.c8
  · change (link 17) * (link 16) * (link 17) * (link 1)⁻¹ = 1
    rw [← map_one s.pair]
    simp only [link,← map_inv,← map_mul]
    exact congrArg s.pair e.c9
  · change s.root p.r * s.pair (Y 1) * s.root p.r * s.pair (Y 1) = 1
    rw [r]
    exact s.cycle p.cycle
  · change (link 4) * (link 0) * (link 4)⁻¹ * (link 18)⁻¹ = 1
    rw [← map_one s.pair]
    simp only [link,← map_inv,← map_mul]
    exact congrArg s.pair e.c11
  · change (link 0) * (link 11) * (link 0)⁻¹ * (link 11)⁻¹ = 1
    rw [← map_one s.pair]
    simp only [link,← map_inv,← map_mul]
    exact congrArg s.pair e.c12
  · change (link 9) * (link 3) * (link 9)⁻¹ * (link 3)⁻¹ = 1
    rw [← map_one s.pair]
    simp only [link,← map_inv,← map_mul]
    exact congrArg s.pair e.c13
  · change (link 9) * (link 4) * (link 9)⁻¹ * (link 4)⁻¹ = 1
    rw [← map_one s.pair]
    simp only [link,← map_inv,← map_mul]
    exact congrArg s.pair e.c14
  · change (link 10) * (link 11) * (link 10)⁻¹ * (link 12)⁻¹ = 1
    rw [← map_one s.pair]
    simp only [link,← map_inv,← map_mul]
    exact congrArg s.pair e.c15
  · change s.root p.r * s.pair (Y 7) * (s.root p.r)⁻¹ * s.pair (Y 6) = 1
    have u : s.pair (Y 1) * s.pair (Y 2) * (s.pair (Y 1))⁻¹ = s.pair (Y 6) := by
      rw [← map_inv,← map_mul,← map_mul]
      exact congrArg s.pair (mul_inv_eq_one.mp e.c16)
    rw [d]
    rw [t,r] at u
    exact Sail.pulse (s.square p.cycle) u p.travel
  · change (link 7) * (link 0) * (link 7)⁻¹ * (link 0)⁻¹ = 1
    rw [← map_one s.pair]
    simp only [link,← map_inv,← map_mul]
    exact congrArg s.pair e.c17
  · change s.root p.r * s.root p.r * (s.pair (Y 1))⁻¹ = 1
    rw [r,s.square p.cycle,mul_inv_cancel]
  · change (link 2) * (link 6) * (link 2)⁻¹ * (link 19)⁻¹ = 1
    rw [← map_one s.pair]
    simp only [link,← map_inv,← map_mul]
    exact congrArg s.pair e.c19
  · change s.root p.r * s.pair (Y 2) * (s.root p.r)⁻¹ * s.pair (Y 7) = 1
    rw [t,d,p.travel,inv_mul_cancel]
  · change (link 7) * (link 19)⁻¹ * (link 7)⁻¹ * (link 19) = 1
    rw [← map_one s.pair]
    simp only [link,← map_inv,← map_mul]
    exact congrArg s.pair e.c21
  · change (link 2) * (link 4) * (link 2)⁻¹ * (link 4)⁻¹ = 1
    rw [← map_one s.pair]
    simp only [link,← map_inv,← map_mul]
    exact congrArg s.pair e.c22
  · change (link 19) * (link 4) * (link 19)⁻¹ * (link 4)⁻¹ = 1
    rw [← map_one s.pair]
    simp only [link,← map_inv,← map_mul]
    exact congrArg s.pair e.c23
  · change (link 11) * (link 12) * (link 11)⁻¹ * (link 14)⁻¹ = 1
    rw [← map_one s.pair]
    simp only [link,← map_inv,← map_mul]
    exact congrArg s.pair e.c24
  · change (link 14) * (link 12)⁻¹ * (link 5)⁻¹ = 1
    rw [← map_one s.pair]
    simp only [link,← map_inv,← map_mul]
    exact congrArg s.pair e.c25
  · change (link 2)⁻¹ * (link 5) * (link 2) * (link 13)⁻¹ = 1
    rw [← map_one s.pair]
    simp only [link,← map_inv,← map_mul]
    exact congrArg s.pair e.c26
  · change (link 13) * (link 9) * (link 13)⁻¹ * (link 15)⁻¹ = 1
    rw [← map_one s.pair]
    simp only [link,← map_inv,← map_mul]
    exact congrArg s.pair e.c27
  · change (link 15) * (link 9)⁻¹ * (link 15) * (link 9)⁻¹ = s.pair (s.j,1)
    simp only [link,← map_inv,← map_mul]
    exact congrArg s.pair e.c28
  · change (link 0) * (link 11) * (link 18)⁻¹ = 1
    rw [← map_one s.pair]
    simp only [link,← map_inv,← map_mul]
    exact congrArg s.pair e.c29
  · change (link 7) * (link 19)⁻¹ * (link 6) = 1
    rw [← map_one s.pair]
    simp only [link,← map_inv,← map_mul]
    exact congrArg s.pair e.c30

theorem solution : ∃ (G : Type) (_ : Group G), Nonempty (Solution G) :=
  ⟨sign.ambient,inferInstance,prepared sign pair⟩

#print axioms prepared
#print axioms solution

end

end MIPStar.Connes.Twine
