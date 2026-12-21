import Deprecated.Connes.Phase3Gap.Reef
import Deprecated.Connes.Phase3Gap.BayRecoverBase
import Deprecated.Connes.Phase3Small.SweepPrice
import Deprecated.Connes.Phase3Gap.BranchBits

/-! Use an unchanged column for the second mirror and the three labels
of the moved column to see one corner of the commutator. -/
namespace MIPStar.Connes.Phase3Gap.Reef
open Branch
open Square Matrix AltPort Weft
open Win (sign)
noncomputable section
variable {n m l t d k : ℕ} {s : Layout n l t} {c : Board n m}
  {col : Bay.Code (m+t) l} {code : Bay.Code l (m+t)} {z : Fin t → Fin m × J} {T : Rect d k} {ε : ℝ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 32768

def clear (c : Board n m) (code : Bay.Code l (m+t)) (col : Bay.Code (m+t) l) (f : Face l) : Prop :=
  (∀ y, hidden col f.index y = false) ∧
  match code f.index with
  | none => True
  | some v => (∀ y : Fin m, c.color y = f.axis → Fin.castAdd t y ≠ v.right) ∧
              (∀ i : Fin t, Fin.natAdd m i ≠ v.right)

instance (c : Board n m) (code : Bay.Code l (m+t)) (col : Bay.Code (m+t) l) (f : Face l) :
    Decidable (clear c code col f) := by
  unfold clear
  cases code f.index <;> dsimp <;> infer_instance

def safe (s : Layout n l t) (c : Board n m) (code : Bay.Code l (m+t)) (col : Bay.Code (m+t) l)
    (z : Fin t → Fin m × J) : Prop :=
  ∀ i : Fin t, clear c code col (s.moved i).first ∧ clear c code col (s.moved i).last ∧
    c.color (z i).1 = (s.moved i).last.axis

instance (s : Layout n l t) (c : Board n m) (code : Bay.Code l (m+t)) (col : Bay.Code (m+t) l) (z : Fin t → Fin m × J) :
    Decidable (safe s c code col z) := by unfold safe; infer_instance

theorem tested (u : Weft.Trial (Bay.play (mute (play s c) col) code) T ε) {f : Face l} (hc : clear c code col f)
    {y : Fin (m+t)} (e : y ∈ (play s c).choices f.index)
    (v : (∃ j : Fin m, y = Fin.castAdd t j ∧ c.color j = f.axis) ∨ ∃ j : Fin t, y = Fin.natAdd m j)
    (a b : I) (r : (play s c).check f.index y a b = false) :
    32*size ((u.P f.index).P a*T*(u.Q y).P b) ≤ ε := by
  apply u.test _ _ e a b
  obtain ⟨keep,hc⟩ := hc
  cases w : code f.index with
  | none => simp only [Bay.play,mute,w,keep,Bool.false_or,r]
  | some z =>
    simp only [w] at hc
    have hn : y ≠ z.right := by
      rcases v with ⟨j,rfl,d⟩|⟨j,rfl⟩
      · exact hc.1 j d
      · exact hc.2 j
    simp [Bay.play,mute,w,e,hn,r,keep]

theorem ordinary (u : Weft.Trial (Bay.play (mute (play s c) col) code) T ε) {f : Face l}
    (hc : clear c code col f) {y : Fin m} (v : c.color y = f.axis)
    (h : y ∈ c.choices (s.origin f.index)) (a b : I)
    (e : c.check (s.origin f.index) y a b = false) :
    32*size ((u.P f.index).P a*T*(u.Q (Fin.castAdd t y)).P b) ≤ ε :=
  tested u hc (s.known c _ y h) (.inl ⟨y,rfl,v⟩) a b
    ((old s c _ y a b).trans ((s.compare c _ y h a b).trans e))

theorem turn (u : Weft.Trial (Bay.play (mute (play s c) col) code) T ε) (cert : ready s c z) (check : safe s c code col z) (i : Fin t) :
    let f := (s.moved i).first
    let g := (s.moved i).last
    size (Phase3Weft.comm (u.P f.index) (u.P g.index) f.axis g.axis T)^2 ≤
      15^2*(ε/32)^2 := by
  let f := (s.moved i).first
  let g := (s.moved i).last
  let V := Fin.natAdd m i
  let W := Fin.castAdd t (z i).1
  have a : Square.Close (17*ε/192) (part (u.P f.index) f.axis true*T)
      (T*part (u.Q V) f.axis true) := by
    apply mirror true u.pos
    intro j k e
    apply tested u (check i).1 (s.used c _ i (by simp [Layout.uses])) (.inr ⟨i,rfl⟩) j k
    rw [moved,split]
    apply Bool.eq_false_iff.mpr
    intro hs
    have hn := (Bool.and_eq_true _ _).mp hs |>.1
    apply e
    simpa [Face.test,f] using hn
  have b : Square.Close (17*ε/192) (part (u.P g.index) g.axis true*T)
      (T*part (u.Q W) (z i).2 true) := by
    apply mirror true u.pos
    intro j k e
    exact ordinary u (check i).2.1 (check i).2.2 (cert i).1 j k (Bool.eq_false_iff.mpr fun a => e ((cert i).2 _ _ a))
  have v : Square.Close (4*ε/32) (part (u.P g.index) g.axis true*(T*part (u.Q V) f.axis true))
      (T*part (u.Q V) f.axis true*part (u.Q V) g.axis true) := by
    apply restricted u.pos
    intro j k e r
    apply tested u (check i).2.1 (s.used c _ i (by simp [Layout.uses])) (.inr ⟨i,rfl⟩) j k
    rw [moved,split]
    exact Bool.eq_false_iff.mpr fun h => r ((by
      have h' := (Bool.and_eq_true _ _).mp h |>.2
      simpa [Face.test,f,g,show sign k (s.moved i).first.axis = true from e] using h'))
  have h := Phase3Small.Sweep.turn (Tight.slim (u.P f.index) f.axis)
    (Tight.slim (u.P g.index) g.axis) (Tight.slim (u.Q V) g.axis)
    (part_proj (u.Q V) f.axis true) (part_proj (u.Q W) (z i).2 true)
    (by rw [Tight.slim_proj]; exact a : Square.Close (17*ε/192)
      ((Tight.slim (u.P f.index) f.axis).P true*T) (T*part (u.Q V) f.axis true))
    (by rw [Tight.slim_proj]; exact b : Square.Close (17*ε/192)
      ((Tight.slim (u.P g.index) g.axis).P true*T) (T*part (u.Q W) (z i).2 true))
    (by rw [Tight.slim_proj,Tight.slim_proj]; exact v : Square.Close (4*ε/32)
      ((Tight.slim (u.P g.index) g.axis).P true*(T*part (u.Q V) f.axis true))
      (T*part (u.Q V) f.axis true*(Tight.slim (u.Q V) g.axis).P true))
  simp only [Tight.slim_proj] at h
  dsimp only [Phase3Weft.comm,Phase3Weft.delta]
  exact h.trans (by linarith only [sq_nonneg ε])

end
end MIPStar.Connes.Phase3Gap.Reef
