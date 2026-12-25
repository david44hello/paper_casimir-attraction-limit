<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-25-000158](https://palomar-registry.org/entry?id=PALOMAR-2026-12-25-000158&version=1).**

The formalized main theorems are proved, given cited theorems from the literature and a short step of this paper's own proof (inputs and scope exceptions listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 25, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_casimir-attraction-limit/
<!-- LIVE-LINKS-END -->

# No Passive Material or Surface Texture Beats Perfect Mirrors for Casimir Attraction Across a Flat Gap: Lean 4 proofs

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_casimir-attraction-limit).

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_casimir-attraction-limit/


Checked with lake comparator and nanoda.

Theorem numbers as in version 1 of the paper.

**Proved.** The numbered results of the paper. Lemma 2.1, Theorems 3.1, 3.2 and 3.4, Propositions 3.3 and 3.5 and Corollaries 3.6 and 3.7 assume no result of others. They are stated for two bodies with a common period that supply no energy, on either side of a flat gap, in vacuum or in a uniform fluid; Proposition 3.3 is for finitely many waves, as in the paper. Theorem 4.1 and Corollary 4.2 are stated in vacuum for bounded response operators. The sums and integrals of the scattering formula converge, the free energy is differentiable in the distance, and ideal mirrors have the values of the limits.

**One result of others is a hypothesis**, only in Theorem 4.1 and Corollary 4.2: the formula of Lifshitz and Pitaevskii for the change of the free energy (`ChangeFormula`), in the form for bounded response operators that the paper uses.

**Other hypotheses.** The scattering formula is the definition of the free energy. A body is given by its reflection operator, whose matrix elements are measurable functions of the frequency and the Bloch vector `q`. The Bloch vectors run over one fixed fundamental domain of the reciprocal lattice, for example the Brillouin zone. That the reflection operators at `q` and at `q + G` agree after the change of labels of the waves, as they do for real bodies, is not a hypothesis. Without it the free energy and the pressure can depend on the chosen domain. The theorems hold for each fixed choice, the same for all bodies that are compared. A fluid in the gap has `ε, μ > 0` at every imaginary frequency, `εμ` is measurable and above a positive constant at high frequency, and `εμξ² → 0` for `ξ → 0`. For temperatures above zero the integral over the Bloch vectors has a limit for the frequency going to zero, at every distance. Theorem 4.1 assumes the sum rule, `K₂ ≥ 0` and the bounds of (H5), as in the paper. Lemma 2.1 starts from the energy that passes the plane at the edge of the gap. A second form starts from Maxwell's equations, for body 1 and for one solution at a time, with continuously differentiable fields `E`, `H` that vanish far below the gap, and `E`, `H`, `D`, `B` square integrable. It bounds the reflected amplitudes of this solution. It does not give the property of the reflection operator, because it is not proved that every incoming amplitude has a solution. In Section 4 the operator `∇×∇× + ξ²/c²` enters by three properties (`FreeOperator`). `theorem_4_1` and `corollary_4_2` are stated for responses for which the scattering formula converges. `theorem_4_1_scattering` and `corollary_4_2_scattering` are stated for the free energy of passive bodies, and they have the hypothesis `Represents`: the logarithm in the scattering formula equals the function `Λ` of the responses to which `ChangeFormula` applies. The paper writes `Λ` with four determinants (step 1 of the proof of Theorem 4.1). They do not occur in Lean.

**Not in Lean.** Section 5 and the appendix (real materials, measurements and gratings), and the points in the last section of [WHAT_TO_READ.md](WHAT_TO_READ.md).

[WHAT_TO_READ.md](WHAT_TO_READ.md) explains the statements, the definitions and the places where a proof takes another route than the paper, and lists what is not formalized.

`RegistryChallenge.lean` is the one file with open proofs. It states the 23 compared theorems, with all definitions, for an independent check with `lake comparator`, which runs `nanoda` as a second kernel.

## How to verify

Install `elan`. It reads the Lean version from `lean-toolchain`. Then run in this folder:

```bash
./scripts/check.sh
```

Expected final lines:

```text
Audited 36 distinct declarations across 29 mapped rows (11 unmapped).
PASS AUDIT.md matches the permitted axiom reports.
PASS Build, source scan and mapped declaration audit.
```

The library has 26 files with about 9,400 lines.

Every statement uses only Lean's three standard axioms `propext`, `Classical.choice` and `Quot.sound`. To print them for the compared theorems, run `lake env lean PrintAxioms.lean`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
