import Connes.Phase3Wing.Seed
import Connes.Phase3Wing.PlumCheck

/-! A temporary schedule for the three reports needed before collecting
the final directions, with all other incomplete reports postponed. -/
namespace MIPStar.Connes.Phase3Wing.Plum
open Square Prism Matrix AltPort Trit Clip Cross
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

def primer (y : Fin 60) : Lens 98 :=
  match find y with
  | .key i b => .key i b
  | .pair i j p q n =>
    .pair i j p q (if n = 0 then 0 else if y.val ∈ [11,14,15] then 1 else 2)

theorem primer_valid : valid scheme primer = true := by decide

private theorem tests : planned scheme primer 0 [(1,3),(1,5),(2,3)] = true := by decide

theorem seed : Balance.Early scheme primer := by
  intro d k T Q δ g h
  have hm0 := h.row (0,0) (1,0) (2,0) 0 1
    rfl (by decide) (by decide) rfl (by decide) (by decide)
  have hm1 := h.row (3,0) (4,0) (5,0) 34 35
    rfl (by decide) (by decide) rfl (by decide) (by decide)
  have hm2 := h.row (6,0) (7,0) (8,0) 48 49
    rfl (by decide) (by decide) rfl (by decide) (by decide)
  have cv0 := h.row (0,0) (3,0) (6,0) 2 3
    rfl (by decide) (by decide) rfl (by decide) (by decide)
  have cv1 := h.row (1,0) (4,0) (7,0) 10 11
    rfl (by decide) (by decide) rfl (by decide) (by decide)
  have cv2 := h.row (2,0) (5,0) (8,1) 24 25
    rfl (by decide) (by decide) rfl (by decide) (by decide)
  have q3 := Balance.magic_anti hm0 hm1 hm2 cv0 cv1 cv2
  have x5 := Balance.extend_anti hm1.symm (h.paired (1,0) (4,0) 10 rfl) q3
  have x3 := Twine.switch (Balance.extend_anti hm0 (h.paired (3,0) (0,0) 2 rfl) (Twine.switch q3))
  intro y i j p q f
  have m := List.all_eq_true.mp tests y (by simp)
  simp [f] at m
  have a : ∀ z ∈ ([(1,3),(1,5),(2,3)] : List (Fin 60 × Fin 60)),
      Slide T (35936*δ) (g.u (z.1,0)) (g.u (z.2,0)) true := by
    intro b u
    simp only [List.mem_cons,List.not_mem_nil,or_false] at u
    rcases u with rfl|rfl|rfl
    · exact q3.mono (by linarith only [g.nonneg])
    · exact x5
    · exact x3
  apply a ((scheme i).key.1,(scheme j).key.1)
  simpa using m

#print axioms seed
end MIPStar.Connes.Phase3Wing.Plum
