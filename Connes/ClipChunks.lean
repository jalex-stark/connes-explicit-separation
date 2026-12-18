module

public import Connes.ClipSound
public import Connes.ClipPerfect

@[expose] public section
/-! CLIP §5. Bound memory in kernel reduction by checking lists in pieces. -/
namespace MIPStar.Connes.Clip

theorem together {α : Type} {L : List α} {p : α → Bool} (k : ℕ)
    (a : (L.take k).all p = true) (b : (L.drop k).all p = true) :
    L.all p = true := by
  have h : (L.take k ++ L.drop k).all p = true := by rw [List.all_append,a,b]; rfl
  rwa [List.take_append_drop] at h

theorem sublist {α : Type} {L : List α} {p : α → Bool} (k t : ℕ)
    (a : ((L.drop k).take t).all p = true) (b : (L.drop (k+t)).all p = true) :
    (L.drop k).all p = true := by
  apply together t a
  rwa [List.drop_drop]

end MIPStar.Connes.Clip
