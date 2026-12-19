import Connes.Phase3Wing.VeinMixed

/-! The same row and direction primitives work at 5/12 of the
original price. Retain the raw observation errors in each proof. -/
namespace MIPStar.Connes.Phase3Wing.Vein
open Matrix AltPort Square Trit Clip Cross Prism
noncomputable section
variable {d k w l : ℕ} {T : Rect d k} {δ : ℝ}
  {Q : Clip.Bits w k} {g : Registers T Q δ} {s : Scheme l w}
set_option maxHeartbeats 2200000
set_option maxRecDepth 32768

def Evidence (_g : Registers T Q δ) (s : Scheme l w) :=
  ∀ x, ∃ Z, Plays T Q Z (s x) (12/5*δ)

theorem of_raw (g : Registers T Q δ) {X : Fin l → Obs d}
    (h : Raw T Q X s (12/5*δ)) : Evidence g s :=
  fun i => ⟨_,h i⟩

namespace Evidence

theorem near (h : Evidence g s) (p q : Pin w) (i : Fin l)
    (t : linked (s i) p.1 q.1 = true) : Near T (Clip.read Q p) (Clip.read Q q) δ := by
  obtain ⟨Z,z⟩ := h i
  have f {a b : Pin w} (u : a.1 = (s i).key.1) (v : tagged (s i) b.1 = true) :
      Near T (Clip.read Q a) (Clip.read Q b) δ := by
    obtain ⟨r,c,e⟩ := List.any_eq_true.mp v
    have k : Near T (Clip.read Q (s i).key) (Clip.read Q r) δ :=
      (Graft.near (z.tests _ c) (Clip.proj Q _) (Clip.proj Q _)
        (g.left_proj r) (g.agree r)).mono (by linarith only [g.nonneg])
    exact ((k.change u).flip.change (beq_iff_eq.mp e).symm).flip
  simp only [linked,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at t
  rcases t with ⟨u,v⟩|⟨u,v⟩
  · exact f u v
  · exact (f (a := q) (b := p) u v).flip

theorem paired (h : Evidence g s) (p q : Pin w) (i : Fin l)
    (t : linked (s i) p.1 q.1 = true) :
    AtVec T (2048*δ) (g.u p * g.u q) (g.u q * g.u p) :=
  commute (g.left_proj p) (g.left_proj q) (Clip.proj Q p) (Clip.proj Q q)
    (g.agree p) (g.agree q) (h.near p q i t) g.nonneg

theorem keeps (h : Evidence g s) (F : Scene g) (p : Pin w) (j : J) (i : Fin l)
    (t : linked (s i) (F.addr j) p.1 = true) : F.Keeps p j :=
  h.paired (F.addr j,0) p i t

theorem tested (h : Evidence g s) (p q r : Pin w) (i : Fin l)
    (a : (s i).key = p) (b : q ∈ (s i).tests) (c : r ∈ (s i).tests) : g.Branch p q r := by
  obtain ⟨Z,z⟩ := h i
  rw [← a]
  have e := restricted (g.left_proj (s i).key) (g.left_proj q) (Clip.proj Q _) (Clip.proj Q _)
    (g.agree _) (g.agree q) (z.tests q b)
  have f := restricted (g.left_proj (s i).key) (g.left_proj r) (Clip.proj Q _) (Clip.proj Q _)
    (g.agree _) (g.agree r) (z.tests r c)
  exact (e.trans f.symm).mono (by linarith only [g.nonneg])

theorem row (h : Evidence g s) (p q r : Pin w) (i j : Fin l)
    (a : (s i).key = p) (b : q ∈ (s i).tests) (c : r ∈ (s i).tests)
    (d : (s j).key = flip p) (e : q ∈ (s j).tests) (f : flip r ∈ (s j).tests) :
    Row g p q r := by
  obtain ⟨Z,z⟩ := h i
  apply close_row (h.tested p q r i a b c) (h.tested _ _ _ j d e f)
  rw [← a]
  exact (interchange (g.left_proj (s i).key) (g.left_proj q)
    (Clip.proj Q _) (Clip.proj Q _) (g.agree _) (g.agree _) (z.tests q b)).mono
      (by linarith only [g.nonneg])

#print axioms row
end Evidence

def wide (g : Registers T Q δ) : Registers T Q (12/5*δ) :=
  ⟨by linarith only [g.nonneg],g.mat,g.proj,fun i => (g.copy i).mono (by linarith only [g.nonneg])⟩

theorem lower {f : Plan l w} {X : Fin l → Obs d} (v : valid s f = true)
    (e : Layer s f 0 T X Q (12/5*δ)) (i : Fin w) (u : (f i).stage ≤ 0) :
    ∃ g : Registers T (standin Q f 0 i) δ, Evidence g (cut s f 0) := by
  have a (y : Fin w) (j : (f y).stage ≤ 0) : Copy T (yes (Q y)) δ := by
    have t := Vein.mirror e.nonneg e.raw (passed v _ (Nat.eq_zero_of_le_zero j))
    rw [show 5/12*(12/5*δ) = δ by ring] at t
    exact t
  have t (y : Fin w) : Copy T (yes (standin Q f 0 i y)) δ := by
    dsimp only [standin]
    split
    next hy => exact a y hy
    next => exact a i u
  unfold Copy at t
  choose A p h using t
  exact ⟨⟨by linarith only [e.nonneg],A,p,h⟩,Vein.of_raw _ (BlockWing.standin_raw v e i)⟩

#print axioms lower
end
end MIPStar.Connes.Phase3Wing.Vein
