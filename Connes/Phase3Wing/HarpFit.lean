import Connes.Phase3Wing.HarpTable

/-! A central change of sign at two vertices preserves all exact
edge equations after the corresponding four slot changes. -/
namespace MIPStar.Connes.Phase3Wing.Harp
open Square Win
noncomputable section

def mark (x : Fin 53) (i : I) : Bool :=
  decide ((x = 18 ∧ i = 1) ∨ (x = 52 ∧ i = 3))

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem shifted : ∀ x r p, table.slot x r p = (Twine.Frame.table.slot x r p).map
    (fun q => (q.1, mark x (ends r p).1 ^^ mark x (ends r p).2 ^^ q.2)) := by decide

variable {G : Type} [Group G] {l u v w : G}

private theorem signs (h2 : l*l = 1) (hc : ∀ g : G, l*g = g*l)
    (a b f : Bool) (h : u * v⁻¹ = (if f then l else 1) * w) :
    ((if a then l else 1) * u) * ((if b then l else 1) * v)⁻¹ =
      (if a ^^ b ^^ f then l else 1) * w := by
  have inv : l⁻¹ = l := inv_eq_of_mul_eq_one_right h2
  rw [mul_inv_rev,← mul_assoc,mul_assoc _ u,h]
  cases a <;> cases b <;> cases f <;>
    simp [inv,← hc w,← mul_assoc,h2] <;>
    rw [mul_assoc,← hc w,← mul_assoc,h2,one_mul]

def points (l : G) (v : Fin 53 → I → G) (x : Fin 53) (i : I) : G :=
  (if mark x i then l else 1) * v x i

theorem fits (h2 : l*l = 1) (hc : ∀ g : G, l*g = g*l)
    {z : Fin 32 → K → G} {v : Fin 53 → I → G} (h : Twine.Frame.table.Fits l z v) :
    table.Fits l z (points l v) := by
  intro x t p
  rw [shifted]
  specialize h x t p
  cases e : Twine.Frame.table.slot x t p with
  | none => exact True.intro
  | some q =>
    rcases q with ⟨y,f⟩
    rw [e] at h
    exact signs h2 hc (mark x (ends t p).1) (mark x (ends t p).2) f h

#print axioms fits
end
end MIPStar.Connes.Phase3Wing.Harp
