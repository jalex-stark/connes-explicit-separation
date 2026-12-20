# GapFormal golf • astra

Branch `golf/astra` starts at `4685e961`. The entry points are
`Connes.GapFormal.Headlines` and `Connes.GapFormal.Questions`. All twelve
theorems reported by the two check files are in scope, including the eight
additional statements in PORT.md. Keep both check files and the examples
in Headlines unchanged.

## Scorecard in progress

Count each local Lean module reachable by imports once, including the two
entry points. Exclude the external packages and the check scripts themselves.
Lines count LF bytes as in `wc -l`. The two AgyGap imports and their entry
point are counted in the full closure.

| Measure | Base | Working result |
| --- | ---: | ---: |
| Local modules | 3,358 | pending |
| Local lines | 306,916 | pending |
| Local bytes | 13,830,602 | pending |
| GapFormal modules | 1,349 | pending |
| GapFormal lines | 101,301 | pending |
| GapFormal bytes | 4,487,811 | pending |
| Fresh Lake build, both entries | pending | pending |

## Work log

* 2026-12-20 23:24 UTC. Verified the starting revision and the nine pinned
  dependency revisions. The initial import audit finds ten modules (53,804
  bytes) reachable solely through non-headline imports of Headlines. Checking
  declaration reachability before further cuts. The earlier port build took
  2h00m including checks (heavy 1220-960f, 15.9 GB peak). Its largest numeric
  tables are CurveA/B/C and ProductRoots, together about 392 kB. Plan to
  measure a new baseline from the exact starting revision in a local clone,
  then compare the same commands in a clean clone of the final branch.
* Working files and raw build logs are private to `.local/astra/`. No
  changes planned to any shared dependency or the game definitions.

## Commits, remaining candidates and final checks

Pending. Checks will include both complete printed outputs and an axiom audit.
