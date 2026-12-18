# Lean files that this repository does not build

Everything here was written and compiled by AI agents inside a larger private
development, and is reproduced only so that the statements the paper cites can
be read. **Nothing here has been audited, and none of it compiles in this
repository** (the proof of the main theorem was rebuilt once by a second AI
from a private tree; see the root README): the files import modules that are not
included, under their original names (`scratch.connes.…`).

- The files directly in this directory and in `Arch/`, `Binary/`, `Braid/`, `RootSOS/`, `Thom/`,
  `FluxFit/`, `Narrow/`, `Weft/` are cited in the paper's Appendix A. Most
  belong to the proof of the paper's main theorem
  (`MIPStar.Connes.Double.First.closed`, three questions, gap 2^−590); a few
  (`AltInternality`, `Thom/*`, `HeatTight`, `HeatSign`, `RootSOS/Audit`,
  `Clip57Counts`) belong to side results.
- `tradeoff/` holds the games of the paper's Appendix B (for example 17 × 12
  questions with 16 × 16 answers and gap 2^−492). They rest on a finite
  obstruction, `Skew.no`, that is also not included.
