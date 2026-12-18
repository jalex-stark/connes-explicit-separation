module

public import Connes.Cross.Level

@[expose] public section
/-! Reading the conditions at a retained question. All incidence
checks reduce to equalities of addresses or short lists of tags. -/
namespace MIPStar.Connes.Cross

open Matrix ThomGame.Analysis Square Trit Clip
noncomputable section
variable {d k w l : ℕ} {T : Rect d k} {δ : ℝ}
  {Q : Clip.Bits w k} {g : Registers T Q δ}
  {s : Scheme l w} {p q r : Pin w} {i j m : J} {x y : I}
  {n e f : ℕ} {F : Scene g}

def Verified (_g : Registers T Q δ) (s : Scheme l w) :=
  ∀ x, ∃ Z, Plays T Q Z (s x) δ

theorem of_raw (g : Registers T Q δ) {X : Fin l → Obs d}
    (h : Raw T Q X s δ) : Verified g s :=
  fun i => ⟨_,h i⟩

namespace Verified

theorem near (h : Verified g s) (p q : Pin w) (i : Fin l)
    (t : linked (s i) p.1 q.1 = true) : Near T (read Q p) (read Q q) δ := by
  obtain ⟨Z,z⟩ := h i
  have f {a b : Pin w} (u : a.1 = (s i).key.1) (v : tagged (s i) b.1 = true) :
      Near T (read Q a) (read Q b) δ := by
    obtain ⟨r,c,e⟩ := List.any_eq_true.mp v
    have k := near_of_meet (z.tests _ c) (Clip.proj Q _) (Clip.proj Q _)
      (g.left_proj r) (g.agree r)
    exact ((k.change u).flip.change (beq_iff_eq.mp e).symm).flip
  simp only [linked,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at t
  rcases t with ⟨u,v⟩|⟨u,v⟩
  · exact f u v
  · exact (f (a := q) (b := p) u v).flip

theorem paired (h : Verified g s) (p q : Pin w) (i : Fin l)
    (t : linked (s i) p.1 q.1 = true) :
    AtVec T (2048*δ) (g.u p * g.u q) (g.u q * g.u p) :=
  commute (g.left_proj p) (g.left_proj q) (Clip.proj Q p) (Clip.proj Q q)
    (g.agree p) (g.agree q) (h.near p q i t) g.nonneg

theorem keeps (h : Verified g s) (F : Scene g) (p : Pin w) (j : J) (i : Fin l)
    (t : linked (s i) (F.addr j) p.1 = true) : F.Keeps p j :=
  h.paired (F.addr j,0) p i t

theorem tested (h : Verified g s) (p q r : Pin w) (i : Fin l)
    (a : (s i).key = p) (b : q ∈ (s i).tests) (c : r ∈ (s i).tests) : g.Branch p q r := by
  obtain ⟨Z,z⟩ := h i
  rw [← a]
  exact g.branch (z.tests q b) (z.tests r c)

theorem row (h : Verified g s) (p q r : Pin w) (i j : Fin l)
    (a : (s i).key = p) (b : q ∈ (s i).tests) (c : r ∈ (s i).tests)
    (d : (s j).key = flip p) (e : q ∈ (s j).tests) (f : flip r ∈ (s j).tests) :
    Row g p q r := by
  obtain ⟨Z,z⟩ := h i
  apply close_row (h.tested p q r i a b c) (h.tested _ _ _ j d e f)
  rw [← a]
  exact g.pair (z.tests q b)

end Verified
end
end MIPStar.Connes.Cross
