import Connes.ClipPerfect
import Deprecated.Connes.Sync.Raw
import Deprecated.Connes.WirePerfect

/-! ECHO §2. The same signed regular representation answers ordinary
pin queries and right-hand copies of the four-way measurements. -/
namespace MIPStar.Connes.Echo
open Square Trit Wire Clip
open Win hiding K size
noncomputable section

variable {n m w l : ℕ} (c : Board n m) (p : Plan n w)
  (o : Fin l → Origin n m w)
  {G : Type} [Group G] (z : Fin m → K → G) (v : Fin n → I → G) {j : G}

attribute [local irreducible] effect in
def joined (hj : j ≠ 1) : CoStrategy (Fin l) (Fin w ⊕ Fin l) I I (H G) where
  ψ := state j
  norm_ψ := state_norm j hj
  alice := (pull o (exactPlay c p z v j hj)).alice
  bob := Sum.elim (exactPlay c p z v j hj).bob
    (fun x => (Sync.both c z v j hj).bob (o x).left)
  alice_pos := (pull o (exactPlay c p z v j hj)).alice_pos
  bob_pos := by
    rintro (y|x) b
    · exact (exactPlay c p z v j hj).bob_pos y b
    · exact (Sync.both c z v j hj).bob_pos (o x).left b
  alice_sum := (pull o (exactPlay c p z v j hj)).alice_sum
  bob_sum := by
    rintro (y|x)
    · exact (exactPlay c p z v j hj).bob_sum y
    · exact (Sync.both c z v j hj).bob_sum (o x).left
  comm := by
    rintro x (y|a) i b
    · exact (exactPlay c p z v j hj).comm ((o x).left,0) y i b
    · exact Win.commute _ _ _ _ _ _

attribute [local irreducible] effect in
theorem diagonal (hj : j ≠ 1) (hc : ∀ r : G, j*r = r*j) (x : Fin l) (a b : I) (t : a ≠ b) :
    let S := joined c p o z v hj
    S.alice x a (S.bob (.inr x) b S.ψ) = 0 :=
  Sync.copies c z v hj hc (o x).left a b t

end
end MIPStar.Connes.Echo
