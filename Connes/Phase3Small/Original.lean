import Connes.Phase3Small.Coding

/-! A full report uses the first two axes on both sides. Thus the same
extraction argument can be applied to the older Double and Shard tables. -/
namespace MIPStar.Connes.Phase3Small.Original
open Square
open Double (Roles Readout Reply Test bitA bitB Slot Reps)
open Duo (Site edge)
variable {w : Roles} {c : Test} {l t d k : ℕ} {T : Rect d k} {δ : ℝ}

def frame (w : Roles) : Frame := ⟨w,fun _ => (0,1),fun _ => (0,1)⟩

theorem left (w : Roles) (u : Site) (a i : I) :
    (frame w).left u a = (frame w).left u i ↔ a = i :=
  (by decide : ∀ a i : I, (bitA 0 a,bitA 1 a) = (bitA 0 i,bitA 1 i) ↔ a=i) a i

theorem right (w : Roles) (v : Site) (b j : I) :
    (frame w).right v b = (frame w).right v j ↔ b = j :=
  (by decide : ∀ x b j, (bitB x 0 b,bitB x 1 b) = (bitB x 0 j,bitB x 1 j) ↔ b=j) (w.col v) b j

theorem same (w : Roles) (c : Test) (x y : J) (a b : Reply) :
    (frame w).check c x y a b = Double.check w c x y a b := by
  apply Bool.eq_iff_iff.mpr
  simp only [Frame.check,Frame.test,Double.check,Double.test,Bool.and_eq_true,
    decide_eq_true_eq,left,right]
  simp [Frame.cross,frame,edge,bitA,bitB]

theorem played (w : Roles) (c : Test) (f : Readout l) (g : Readout t) :
    (frame w).played c f g = Double.played w c f g := by
  unfold Frame.played Double.played
  simp only [same]

theorem usable {u v : Slot} (h : Double.reach w u v) : (frame w).usable u v :=
  ⟨h,fun i j a b _ => ⟨(left w u.1 i u.2).mp a,(right w v.1 j v.2).mp b⟩⟩

#print axioms played
end MIPStar.Connes.Phase3Small.Original
