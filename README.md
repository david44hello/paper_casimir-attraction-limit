# No Passive Material or Surface Texture Beats Perfect Mirrors for Casimir Attraction Across a Flat Gap

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/PZWXX.DVBCK  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25605258  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25598013

## Abstract

Neutral bodies as a rule attract each other at small distances. These van der Waals and Casimir forces make powders clump and colloids clot, hold layered crystals together and let the parts of small machines stick. How strong can a clever choice of material and structure make them? For extended bodies general limits were known only between flat, layered ones. We prove that two extended bodies on either side of a flat gap, whatever their material, shape and surface texture, never attract each other more strongly than two ideal mirrors under the same conditions, the case that Casimir solved in 1948 for zero temperature. The limit holds for the mean pressure and for the energy per area of the gap, at every distance and temperature, in vacuum and in uniform fluids, and covers magnetic, chiral and nonreciprocal materials. It assumes thermal equilibrium, the standard scattering theory of these forces for bodies that respond linearly and supply no energy, and a period along the gap, which may be as large as one likes; bodies without a period are covered where the limit of periodic ones exists. Repulsion, long sought with such materials, is limited as well: in vacuum at zero temperature its energy is at most 7/8 of Casimir's value, and its pressure at most 14 times his. For local, reciprocal, nonmagnetic materials in vacuum, with a permittivity at imaginary frequencies not below that of vacuum, we also prove that no surface texture has a larger binding energy than the flat, filled body, and, with the sum rule for oscillator strengths, that the densities of electrons and nuclei limit this energy. Measured pressures show how little room is left: at 200 nanometres gold surfaces already reach 63 percent of the limit, so no other material or structure can attract there more than about 1.6 times as strongly. At 10 nanometres theory leaves room for a factor of about eight.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_casimir-attraction-limit/tree/main/lean

The main theorems are checked with `lake comparator` using `nanoda` 0.4.32. The numbered results of the paper are proved in Lean: Lemma 2.1, Theorems 3.1, 3.2, 3.4 and 4.1, Propositions 3.3 and 3.5 and Corollaries 3.6, 3.7 and 4.2, those of Section 4 for bounded response operators. They are stated in 23 theorems, for two bodies with a common period, and the scattering formula is the definition of the free energy. The results of Section 3 and Lemma 2.1 assume no result of the literature. Theorem 4.1 and Corollary 4.2 take one as a hypothesis, the formula of Lifshitz and Pitaevskii for the change of the free energy (Statistical Physics, Part 2, § 80, quoted by Kenneth and Klich, Phys. Rev. Lett. 97, 160401, 2006), in the wider form that the paper uses, for bounded and possibly nonlocal responses. They have two forms. In the first, the bodies need not be passive, the logarithm in the scattering formula is any function of the two responses that changes by this formula, and the scattering formula converges by hypothesis. In the second, for the free energy of passive bodies, the convergence is proved, and the identity of step 1 of the proof of Theorem 4.1, which writes the logarithm as such a function, is a hypothesis, and the four determinants of the paper do not occur. For T > 0 the limit ξ → 0 that defines the term n = 0 exists by hypothesis, at every distance, and the matrix elements of the reflection operators are measurable in ξ and q. The Bloch vectors q run over one fixed zone. It is not asked that the reflection operators at q and at q + G agree up to the labels of the waves, as they do for real bodies, so in Lean the free energy can depend on the choice of the zone. The bounds hold for each choice. Lemma 2.1 is proved from the energy that passes the plane at the edge of the gap. For body 1 its bound is also proved for each single solution of Maxwell's equations with continuously differentiable fields, but not that every incoming wave has a solution. Several proofs take another route, among them the one of Theorem 3.2, which works for all contractions and not only for unitary operators. Not formalized, besides smaller remarks: the derivation of the scattering formula, bodies without a common period and bodies that touch the planes of the gap, that bodies with a translation symmetry do not connect waves with different G, the Kramers–Kronig relation, the sum rule (a hypothesis), the properties of the operator ∇×∇× + ξ²/c² that Section 4 uses, response operators that are not bounded, the remarks after Corollary 3.7 except the formulas for two exchanged waves and, for averages over the waves without the term n = 0, the limits of energy and pressure for other wave fields, and the data on real materials, measurements and gratings in the abstract, the introduction, Section 5 and the appendix.

Theorem numbers as in version 2 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-25-000158&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_casimir-attraction-limit/

## Contents

- `paper/casimir_attraction_limit_v2.pdf`: the paper (v2, 16 pages).
- `paper/casimir_attraction_limit_v2.tex`: its LaTeX source.
- `paper/figures/fig_flat.pdf, paper/figures/fig_structured.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_casimir-attraction-limit/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_casimir-attraction-limit/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 11:30:17 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981434** (`2026-12-24 13:33:11 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_casimir-attraction-limit/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_casimir-attraction-limit/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 15:45:23 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981456** (`2026-12-24 17:52:55 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
