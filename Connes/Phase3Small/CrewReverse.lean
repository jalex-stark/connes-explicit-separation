import Connes.Phase3Small.CrewRotate

/-! The control sign is reversed on the vertical non-magic columns. -/
namespace MIPStar.Connes.Phase3Small.Crew
open Square Matrix
open Win (sign)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε : ℝ} {G : Gates}
variable (s : Attempt (page G) T ε) (c : J) (y : Fin 31) (b : I)
theorem reversed (p : (page G).color y = c)
    (e : ∀ i j, (page G).check ((page G).X 0) y i j = true → sign i c = !(sign j 0)) :
    Square.Close ε ((control s c).val*(T*(s.Q y).P b))
      ((T*(s.Q y).P b)*((s.Q y).spin (fun i => !(sign i 0))).val) := by
  have h := (s.test _ _ ((page G).first y)).signs (fun i => sign i c)
    (fun j => !(sign j 0)) (by rw [p]; exact fun _ _ t => t) e
  have v := Square.Close.rproj h ((s.Q y).proj b)
  change Square.Close _ ((control s c).val*T*(s.Q y).P b)
    (T*((s.Q y).spin (fun i => !(sign i 0))).val*(s.Q y).P b) at v
  have w : ((s.Q y).spin (fun i => !(sign i 0))).val * (s.Q y).P b = (s.Q y).P b * ((s.Q y).spin (fun i => !(sign i 0))).val :=
    ((s.Q y).at_right _ _).trans ((s.Q y).at_left (fun i => pm (!(sign i 0))) b).symm
  rw [Matrix.mul_assoc,Matrix.mul_assoc T,w,← Matrix.mul_assoc T] at v
  exact v.mono (by linarith)

#print axioms reversed
end
end MIPStar.Connes.Phase3Small.Crew
