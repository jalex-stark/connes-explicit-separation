module

public import Connes.RootSOS.Check

@[expose] public section
/-! KAZHDAN.md §2. Keep the computationally large Boolean expression syntactically
identical across chunk boundaries, with separate small addition proofs. -/

namespace MIPStar.Connes.RootSOS

theorem stitch (f : ℕ → Bool) (i n j m p : ℕ)
    (a : part f i n = true) (b : part f j m = true)
    (hj : i + n = j) (hp : n + m = p) : part f i p = true := by
  subst j p
  exact join a b

end MIPStar.Connes.RootSOS
