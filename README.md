# No Passive Material or Surface Texture Beats Perfect Mirrors for Casimir Attraction Across a Flat Gap

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-28)  
**Permanent record:** https://mathpreprints.org/PZWXX.DVBCK  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25732030  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25598013  
**Hexagon Math:** https://hexagonmath.org/2612.07262

## Abstract

Many materials and surface textures have been proposed to change the van der Waals and Casimir forces between neutral bodies. Between extended bodies a limit on the attractive pressure was known only for flat, layered plates. We prove that no passive material, shape or surface texture attracts more strongly across a flat gap than two perfect mirrors under the same conditions. In thermal equilibrium and within the standard scattering theory of these forces, the limit holds for the free energy and for the mean pressure, both per area of the gap, at every distance and temperature, in vacuum and in uniform isotropic fluids. The bodies are rigid, respond linearly and have a common period along the gap, however large; they may be magnetic, chiral or nonreciprocal. Repulsion is limited as well: in vacuum at zero temperature its energy is at most 7/8 of the value that Casimir found for two mirrors in 1948, and its pressure at most 14 times his. In vacuum, under the sum rule for oscillator strengths and further hypotheses, the densities of electrons and nuclei also limit the binding energy. At 200 nanometres the measured pressure between gold surfaces is already 63 percent of the limit, so no such design can attract more than about 1.6 times as strongly as gold at this distance.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_casimir-attraction-limit/tree/main/lean

The main theorems are checked with lake comparator using nanoda 0.4.32. The numbered results of the paper are proved in Lean: Lemma 2.1, Theorems 3.1, 3.2, 3.4 and 4.1, Propositions 3.3 and 3.5, and Corollaries 3.6, 3.7 and 4.2 (Theorem 1.1 in the introduction collects Theorems 3.1 and 3.2 and is not a separate Lean statement). They are stated in 23 theorems, for two bodies with a common period, and the scattering formula is the definition of the free energy. The results of Section 3 and Lemma 2.1 assume no result of the literature and no step of this paper. Theorem 4.1 and Corollary 4.2 take one published result as an explicit hypothesis, not proved here: the formula of Lifshitz and Pitaevskii for the change of the free energy (Statistical Physics, Part 2, § 80, quoted by Kenneth and Klich, Phys. Rev. Lett. 97, 160401, 2006), in the wider form that the paper uses, for bounded and possibly nonlocal responses. They have two forms. In the first, the bodies need not be passive, the logarithm in the scattering formula is any function of the two responses that changes by this formula, and the scattering formula converges by hypothesis. In the second, for the free energy of passive bodies, the convergence is proved, and one step of this paper's own proof—the identity of step 1 of the proof of Theorem 4.1, which writes the logarithm as such a function—is taken as an explicit hypothesis. No custom Lean axioms are declared. For T > 0 the limit ξ → 0 that defines the term n = 0 exists by hypothesis, at every distance, and the matrix elements of the reflection operators are measurable in ξ and q. Lemma 2.1 is proved from the energy that passes the plane at the edge of the gap, and for body 1 also from Maxwell's equations, for continuously differentiable fields. Several proofs take another route, among them the one of Theorem 3.2, which works for all contractions and not only for unitary operators. Not formalized, besides smaller remarks: the derivation of the scattering formula, bodies without a common period and bodies that touch the planes of the gap, that bodies with a translation symmetry do not connect waves with different G, the Kramers–Kronig relation, the sum rule (a hypothesis), the properties of the operator ∇×∇× + ξ²/c² that Section 4 uses, response operators that are not bounded, the two-wave example before Theorem 3.2, the remark after Theorem 4.1 on limits of bounded responses and the example there of an unbounded response for which the theorem fails, the interlocking stacks of perfect mirrors after Open Question 6.3, the remarks after Corollary 3.7 except the formulas for two exchanged waves and, for averages over the waves without the term n = 0, the limits of energy and pressure for other wave fields, and the data on real materials, measurements and gratings in the abstract, the introduction, Section 5 and Appendix A.

**Version 3 of the paper.** The signed Lean files in `lean/` (checked for versions 1 and 2, where `"ideal mirrors"` stands for `"perfect mirrors"`) are unchanged. All theorem, proposition, lemma, and corollary numbers from 2.1 to 4.2, equations (2.1) and (2.2), and Limits (a) to (e) are the same in version 3. Hypothesis (H5) and Corollary 4.2 now state `"bounded"` in the paper, matching the Lean statements of Section 4. The data for Section 5 now stand in Appendix A, while the work integral behind (H2) and the proof of Proposition 3.3 stand unchanged in Appendix B.

Theorem numbers as in version 3 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-25-000158&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_casimir-attraction-limit/

## Contents

- `paper/casimir_attraction_limit_v3.pdf`: the paper (v3, 20 pages).
- `paper/casimir_attraction_limit_v3.tex`: its LaTeX source.
- `paper/figures/fig_flat.pdf, paper/figures/fig_front.pdf, paper/figures/fig_setting.pdf, paper/figures/fig_structured.pdf`: the figures.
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
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_casimir-attraction-limit/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_casimir-attraction-limit/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-28 23:10:25 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982077** (`2026-12-28 23:47:30 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
