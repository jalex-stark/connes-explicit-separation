import Connes.Phase3Small.HarborRead

/-! A retained three-outcome row can itself serve as the full
representative for its first bit. Transfer the conditional commutator
bound across the adjoint, paying one comparison for each bit. -/
namespace MIPStar.Connes.Phase3Small.Loft
open Square Matrix AltPort Weft
open Mux (Meter)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {a b h c : ℝ}
    (p q w : Meter Bool d) (u v : Meter Bool k)

theorem turn (f : Square.Close a (p.P true*T) (T*u.P true))
    (g : Square.Close b (q.P true*T) (T*v.P true))
    (l : Square.Close h (w.P true*(p.P true*T)) (p.P true*T*v.P true))
    (ck : (a+h)^2+(a+h+a+b)^2 ≤ c^2) (hc : 0 ≤ c) :
    size (q.P true*p.P true*T-p.P true*q.P true*T) ≤ a+b+c := by
  have e := Sweep.turn u v w (p.proj true) (q.proj true)
    (Clip.adjoint f (p.proj _) (u.proj _)) (Clip.adjoint g (q.proj _) (v.proj _))
    (Fletch.flip (w.proj _) (p.proj _) (v.proj _) l)
  have z : size (v.P true*u.P true*Tᴴ-u.P true*v.P true*Tᴴ) ≤ c := (sq_le_sq₀ (rectHSNorm_nonneg _ _) hc).mp (e.trans ck)
  rw [← Sweep.adj,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,
    conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    u.ok.adj,v.ok.adj,← Matrix.mul_assoc,← Matrix.mul_assoc] at z
  let X := p.P true*T-T*u.P true
  let Y := q.P true*T-T*v.P true
  have eq : q.P true*p.P true*T-p.P true*q.P true*T =
      (q.P true*X-X*v.P true-(p.P true*Y-Y*u.P true)) -
        (T*u.P true*v.P true-T*v.P true*u.P true) := by
    simp only [X,Y,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
    abel
  rw [eq]
  refine (Square.size_sub_le _ _).trans (add_le_add ?_ z)
  exact (Square.size_sub_le _ _).trans (add_le_add ((bit_le q v X true).trans f)
    ((bit_le p u Y true).trans g))

def select (P : Obs d) (j : J) (b : Bool) : Meter Bool d :=
  (Tide.meter P).post (fun x => decide (Win.sign x j = b))

theorem selected (P : Obs d) (j : J) (b : Bool) :
    (select P j b).P true = part P j b := by
  rw [Weft.expand,Finset.sum_filter]
  simp [select,Meter.post,Meter.bunch,Tide.meter]

#print axioms turn
#print axioms selected
end
end MIPStar.Connes.Phase3Small.Loft
