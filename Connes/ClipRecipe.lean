module

public import Connes.ClipForbidden

@[expose] public section
/-! CLIP §3. Recovery instructions for old questions. A shared
test can be read in either order, with either orientation of either bit. -/
namespace MIPStar.Connes.Clip

open Matrix Square Trit ThomGame.Analysis
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d k w l : ℕ} {T : Rect d k} {δ : ℝ} {P : Obs d}
  {Q : Bits w k} {s : Scheme l w} {X : Fin l → Obs d}
  {f : Fin w → Probe l} {A : M k}

theorem Near.change {x y : Pin w} (h : Near T (read Q x) A δ)
    (e : y.1 = x.1) : Near T (read Q y) A δ := by
  rcases (show ∀ a b : K, a = b ∨ a = opp b by decide) y.2 x.2 with t | t
  · rwa [Prod.ext e t]
  · rw [read,reply,e,t,pick_other]
    exact h.other

theorem from_tag (n : 0 ≤ δ) (h : Raw T Q X s δ) (e : supplied s f = true)
    {i : Fin l} {x y : Pin w} (a : x.1 = (s i).key.1) (b : tagged (s i) y.1 = true) :
    Near T (read Q x) (read Q y) δ := by
  obtain ⟨t,c,r⟩ := List.any_eq_true.mp b
  obtain ⟨_,p,u⟩ := supplies n h e t
  have z := near_of_meet ((h i).tests _ c) (proj Q _) (proj Q _) p u
  exact ((z.change a).flip.change (beq_iff_eq.mp r).symm).flip

theorem link (n : 0 ≤ δ) (h : Raw T Q X s δ) (e : supplied s f = true)
    {i : Fin l} {x y : Pin w} (g : linked (s i) x.1 y.1 = true) :
    Near T (read Q x) (read Q y) δ := by
  simp only [linked,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at g
  rcases g with ⟨a,b⟩ | ⟨a,b⟩
  · exact from_tag n h e a b
  · exact (from_tag (x := y) (y := x) n h e a b).flip

theorem recover (n : 0 ≤ δ) (h : Raw T Q X s δ) (e : supplied s f = true)
    (r : Recipe l w) (g : allowed s r = true) :
    ∃ Z, Plays T Q Z (target s r) (640*δ) := by
  cases r with
  | use i => exact ⟨X i,(h i).mono (by linarith)⟩
  | solo p =>
    obtain ⟨P,b,u⟩ := supplies n h e p
    refine ⟨trit b b le_rfl,?_,?_⟩
    · rw [trit_act]
      exact u.mono (by linarith)
    · simp [target]
  | both p t i =>
    obtain ⟨Z,v⟩ := build n (proj Q p) (proj Q t) (supplies n h e p)
      (supplies n h e t) (link (i := i) n h e g)
    refine ⟨Z,v.key,?_⟩
    intro u a
    simp only [target,List.mem_singleton] at a
    subst u
    exact v

#print axioms recover

end
end MIPStar.Connes.Clip
