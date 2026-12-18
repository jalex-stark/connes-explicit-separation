module

public import Connes.WideRoute
public import Connes.MuxTrace

@[expose] public section
/-! DUO §5. The four unnormalized corner masses sum to the squared
norm of the initial vector. This gives a lower bound close to one half. -/
namespace MIPStar.Connes.Wide
open Square Matrix ThomGame.Analysis Finset
open Win (gray)
open Mux (Meter mass)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε : ℝ} (g : Magic T ε)

theorem total : ∑ a, size (g.atC (gray a))^2 = size T^2 := by
  let p : Meter I d :=
    let a := g.p 0
    ⟨a.P,a.ok.adj,a.ok.idem,a.ok.orth,a.ok.total⟩
  let q : Meter I k :=
    let a := g.q 0
    ⟨a.P,a.ok.adj,a.ok.idem,a.ok.orth,a.ok.total⟩
  let b := q.post (fun _ => ())
  have e : b.P () = 1 := by
    simpa only [Fintype.sum_unique] using b.ok.total
  have t := mass p b T
  simp only [Fintype.sum_unique,e,Matrix.mul_one] at t
  simpa only [Magic.atC,Obs.E,gray_gray,p] using t

theorem origin (ht : size T = 1) (he : 256*ε ≤ 1) :
    3/8 ≤ size (Nine.start g) := by
  have h := sum_le_sum (s:=univ) fun a _ =>
    pow_le_pow_left₀ (rectHSNorm_nonneg _ _) (g.size_le (gray a)) 2
  rw [total,ht,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have t : 1/2 ≤ size (g.atC 0) + 32*ε := by
    have hn : 0 ≤ size (g.atC 0) := rectHSNorm_nonneg _ _
    have hp := g.pos
    apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
    norm_num at h
    linarith
  exact show 3/8 ≤ size (g.atC 0) by linarith

#print axioms origin
end
end MIPStar.Connes.Wide
