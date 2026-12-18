module

public import Connes.Cross.Facts

@[expose] public section
/-! The estimates on the four incidences of a sign are combined
before paying for the reconstruction of a ternary measurement. -/
namespace MIPStar.Connes.Cross

open Matrix ThomGame.Analysis Square Trit Clip
noncomputable section
variable {d k w l : ℕ} {T : Rect d k} {δ : ℝ} {Q : Clip.Bits w k}
  {g : Registers T Q δ} {s : Scheme l w} {p q r : Pin w}
  {i j m : J} {x y z : Fin w} {n : ℕ} {F : Scene g}

theorem Row.symm (h : Row g p q r) : Row g q p r := ⟨h.second,h.first⟩

theorem extend_anti {u : Pin w} (h : Row g p q r)
    (c : Slide T (2048*δ) (g.u u) (g.u p) false)
    (d : Slide T (65536*δ) (g.u u) (g.u q) true) :
    Slide T (131072*δ) (g.u u) (g.u r) true := by
  have t := Slide.append c d (g.mirrored q)
  rw [show (false ^^ true) = true by decide] at t
  have v := h.first.right (g.mirrored u)
  have a := h.first.symm.left (g.u u)
  exact ((a.trans t).trans v.neg).mono (by linarith only [g.nonneg])

def Law (g : Registers T Q δ) (p q r : Pin w) (n : ℕ) :=
  AtVec T (128*price δ n) (g.u p * g.u q) (g.u r)

/-- Which order of the two pins the old split requires. -/
theorem completed (c : g.Branch p q r)
    (hp : Slide T (8*price δ n) (g.u (F.addr m,0)) (g.u p) true)
    (hq : Slide T (8*price δ n) (g.u (F.addr m,0)) (g.u q) true)
    (hr : F.Keeps r m) (t : AtVec T (2048*δ) (g.u p * g.u q) (g.u q * g.u p)) :
    Law g p q r n ∧ Law g q p r n := by
  have a := g.nonneg
  have b := price_base a n
  have e : 2048*δ ≤ 8*price δ n := by linarith
  have w := g.complete c hp hq (Slide.mono hr e) (by linarith)
  exact ⟨(t.trans w).mono (by linarith only [a,b]),w.mono (by linarith only [a,b])⟩

def Made (_g : Registers T Q δ) (n : ℕ) (D : Request w) :=
  ∃ Z, Plays T Q Z D (512*price δ n)

theorem Verified.original (h : Verified g s) (i : Fin l) (n : ℕ) : Made g n (s i) := by
  obtain ⟨Z,h⟩ := h i
  exact ⟨Z,h.mono (by linarith only [price_base g.nonneg n,g.nonneg])⟩

theorem Verified.triple (h : Verified g s) (i : Fin l)
    (t : linked (s i) x y = true) (b c : Bool)
    (u : Law g (x,0) (y,0) (z,0) n) :
    Made g n ⟨(x,Trit.bit b),[(y,Trit.bit c),(z,Trit.bit (b ^^ c))]⟩ := by
  have f := h.near (x,Trit.bit b) (y,Trit.bit c) i t
  obtain ⟨Z,m⟩ := recover_triple g (signed_pair b c u) f
  exact ⟨Z,m.mono (by linarith only [price_base g.nonneg n,g.nonneg])⟩

end
end MIPStar.Connes.Cross
