# Amplification to gap 1/2 — UNVERIFIED paper write-ups

These PDFs are paper arguments by an AI agent (Codex, "Astra"), internally audited by AI sub-agents only. Parameters were found by numerical search. Only small identities are checked in Lean. No human has reviewed them. They are copied from the development tree as of 2026-12-19 and are not theorems of this repository.

| File | Contents |
|---|---|
| `subspace.pdf` ("Subspace inspection for comparison games", 18 pp.) | 31-bit construction: independent uniform 31-bit questions per player, commuting value 1, finite value ≤ 0.495 (answers < 2^10393 bits) or ≤ 0.4999 (answers < 2^993 bits); fixed-width amplification (Section 8). |
| `amplification.pdf` ("Short questions for a commuting-perfect game", 30 pp.) | 121-bit alternative with smaller answers (< 2^625 bits). |
| `communication.pdf` ("Four messages at half gap", 60 pp.) | Total-communication bounds (both questions and answers, both players); smallest bound in this PDF 13,467,400 bits ≈ 1.68 MB for finite value < 0.499942 (earlier: 14,533,858 bits ≈ 1.82 MB). Later, separate constructions (6,657,612 bits ≈ 832 kB, a Lean theorem in the development tree, port in progress; best as of 2026-12-20, 3,365,968 bits ≈ 421 kB) are not in this copy; see the top-level README. |

See the main README section "UNVERIFIED: amplification to gap 1/2".
