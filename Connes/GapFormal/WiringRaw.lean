import Connes.GapFormal.WiringWords

/-! costpacked.tex. Mixed 2,700-field data seed and 460-field old answer. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Wiring
open Finset Circuit First Feed
open First.Slot (Control Mode Side Prompt Geo Private Shared Pad)
open Wide (V Answer)
open First.Stage (Triple Packet Step Node)
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F X I : Type} [Field F] {a b : Bank F X}

variable [Fintype F] [Algebra (ZMod 2) F] (e : Frame F)

/-- Binary layouts for both old addresses (sec:packed). -/
def pair : Input F (Pair F) (342*18) := (word e).prod (word e)

/-- Shared data using binary addresses and direct field coordinates elsewhere (sec:packed). -/
def shared : Input F (Geo F) (721+17*342) :=
  (pair e).prod ((Input.fields Width.weight).prod
    ((Input.free (Fin 153)).prod (Input.free (Fin 69))))

/-- Store both pilots in binary (sec:packed). -/
def pilots : Input F (Sides F) 36 := (Input.bits e).prod (Input.bits e)

/-- Store the two common flags in binary and both direction records in field coordinates
(sec:packed). -/
def flags : Input F (Flags F) (310+17*2) :=
  (pilots e).prod (Input.fields (Width.info.pair Width.info))

/-- Layout for the shared geometry and privately filled data (sec:packed). -/
def details : Input F (Details F) (2388+17*342) :=
  (shared e).prod (Input.fields ((Width.fill.pair Width.fill).pair (Width.arr 175)))

/-- Assemble the padded seed layout from its three blocks (sec:packed). -/
def vault : Input F (Vault F) (2700+17*346) :=
  (pilots e).prod ((flags e).prod (details e))

/-- Store the seed together with an old 460-field reply (sec:packed). -/
def data : Input F (Vault F × Answer F) (2700+460+17*346) :=
  (vault e).prod (Input.free (Fin 460))

/-- All linear observations of the shared data are available (sec:packed). -/
lemma shared_full : (shared e).Full :=
  ((word_full e).prod (word_full e)).prod ((Input.full_fields Width.weight).prod
    ((Input.full_free _).prod (Input.full_free _)))

omit [Fintype F] in
/-- The pilot inputs support every linear observation (sec:packed). -/
lemma pilot_full : (pilots e).Full := (Input.full_bits e).prod (Input.full_bits e)

/-- The padded seed layout has full access (sec:packed). -/
lemma vault_full : (vault e).Full :=
  (pilot_full e).prod (((pilot_full e).prod
    (Input.full_fields (Width.info.pair Width.info))).prod
    ((shared_full e).prod
      (Input.full_fields ((Width.fill.pair Width.fill).pair (Width.arr 175)))))

/-- The combined seed and reply layout has full access (sec:packed). -/
lemma data_full : (data e).Full := (vault_full e).prod (Input.full_free _)

#print axioms data
#print axioms vault_full
#print axioms data_full
end MIPStar.GapFormal.ScalePrice.Wiring
