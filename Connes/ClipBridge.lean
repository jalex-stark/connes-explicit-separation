module

public import Connes.ClipRecipe
public import Connes.WireSound

@[expose] public section
/-! CLIP §3. Checked implications let us use the shared-sign
soundness proof even when many questions have been removed. -/
namespace MIPStar.Connes.Clip

open Square Trit ThomGame.Analysis
noncomputable section

variable {n m w l d k : ℕ} {T : Rect d k} {δ : ℝ}
  {Q : Bits w k} {s : Scheme l w} {X : Fin l → Obs d}
  {c : Board n m} {p : Wire.Plan n w} {f : Fin w → Probe l}

abbrev Guide (l w n m : ℕ) := A n m → Recipe l w

def permits (s : Scheme l w) (u : Guide l w n m) : Bool :=
  (List.finRange ((n+m)*2)).all fun i => allowed s (u (idxA.symm i))

def entails (s : Scheme l w) (u : Guide l w n m) (r : Wire.Test n m w) : Bool :=
  let q := target s (u r.x)
  (List.finRange 3).all fun a => (List.finRange 2).all fun b =>
    r.accept a b || forbids q r.y a b

def enough (s : Scheme l w) (u : Guide l w n m) (c : Board n m) (p : Wire.Plan n w) :=
  (Wire.rules c p).all (entails s u)

theorem authorize {u : Guide l w n m} (h : permits s u = true) (z : A n m) :
    allowed s (u z) = true := by
  have t := List.all_eq_true.mp h (idxA z) (by simp)
  simpa only [Equiv.symm_apply_apply] using t

theorem clash {u : Guide l w n m} (e : enough s u c p = true)
    {r : Wire.Test n m w} (h : r ∈ Wire.rules c p) {i : J} {j : K}
    (t : r.accept i j = false) :
    forbids (target s (u r.x)) r.y i j = true := by
  have f := List.all_eq_true.mp e r h
  have g := List.all_eq_true.mp (List.all_eq_true.mp f i (by simp)) j (by simp)
  simpa only [t,Bool.false_or] using g

theorem bridge (nδ : 0 ≤ δ) (h : Raw T Q X s δ) (e : supplied s f = true)
    {u : Guide l w n m} (a : permits s u = true) (g : enough s u c p = true) :
    Nonempty (Wire.Play c p T (3*(640*δ))) := by
  choose P hp using fun z => recover nδ h e (u z) (authorize a z)
  refine ⟨P,Q,by positivity,?_⟩
  intro r q i j v
  exact (hp r.x).bad (by positivity) (clash g q v)

#print axioms bridge

end
end MIPStar.Connes.Clip
