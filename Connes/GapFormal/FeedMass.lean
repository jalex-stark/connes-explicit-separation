import Connes.GapFormal.FeedProduct

/-! costfirst.tex. The actual product-game mass on every pair of questions. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Feed
open Connes.Dinur Connes.Dinur.Bridge BridgeJoin
open Signal (Draw)
open First First.Arc First.Stage First.Slot
open Wide (V Answer Lines through)
open Incidence (Pairing Design)
open Sampler (Plan)
open Finset
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
local notation "U" => Draw.uniform

variable {S X Y A B : Type} [Fintype S] [Nonempty S] [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] (G : Game X Y A B) (a : S → X) (b : S → Y)
    (h : ∀ f, avg G f = (U S).E (fun s => f (a s) (b s))) {n : ℕ}
include h

omit [Fintype A] [Fintype B] in
/-- Recover the weight of an individual question pair from the seed law (sec:intermediate). -/
lemma atom (x : X) (y : Y) :
    G.μ x y = (U S).E (fun s => hit x (a s) y (b s)) := by
  rw [← h (fun u v => hit x u y v)]
  simp [avg,hit]

/-- Compute a product game's question weights using a vector of independent seeds
(sec:intermediate). -/
lemma atoms (x : Fin n → X) (y : Fin n → Y) :
    (G.pow n).μ x y = (U (Fin n → S)).E (fun s =>
      hit x (fun i => a (s i)) y (fun i => b (s i))) := by
  rw [Game.μ_pow]
  simp_rw [atom G a b h]
  rw [← multipoint (fun i s => hit (x i) (a s) (y i) (b s))]
  exact Draw.cong (U (Fin n → S)) fun s => all_hit x (fun i => a (s i)) y (fun i => b (s i))

/-- Express arbitrary product-game averages with the generated questions (sec:intermediate). -/
theorem generated (f : (Fin n → X) → (Fin n → Y) → ℝ) :
    avg (G.pow n) f = (U (Fin n → S)).E (fun s => f (a ∘ s) (b ∘ s)) := by
  simp only [avg,atoms G a b h,← Draw.scale',← Draw.sum]
  apply Draw.cong
  intro s
  simp [hit,Function.comp_def]

#print axioms atoms
#print axioms generated
end MIPStar.GapFormal.ScalePrice.Feed
