# No Passive Material or Surface Texture Beats Perfect Mirrors for Casimir Attraction Across a Flat Gap

Lean 4 proofs of the numbered results of the paper with this title by Dave Goel ([doi:10.5281/zenodo.25598013](https://doi.org/10.5281/zenodo.25598013)). Theorem 4.1 and Corollary 4.2 are proved for bounded response operators, given a published formula for the change of the free energy.

Neutral bodies exert van der Waals and Casimir forces on each other. Two bodies lie on either side of a flat gap of width $`d`$ and are periodic along it, with a common period. Their interaction free energy $`\mathcal F(d)`$ per area is given by the scattering formula, a sum of $`\operatorname{Re}\ln\det(1 - PR_1PR_2)`$ over frequencies and Bloch vectors. $`R_1`$ and $`R_2`$ are the reflection operators of the bodies, and $`P`$ is the decay of the waves across the gap. The attractive pressure is $`p = \partial\mathcal F/\partial d`$.

## What is compared

`lean/RegistryChallenge.lean` has the definitions and the theorems. It imports Mathlib only. The library in `lean/CasimirCeiling/` proves the theorems, and `lean/RegistrySolution.lean` makes them visible. The scattering formula is the definition of $`\mathcal F`$. The bodies supply no energy, and the matrix elements of $`R_1`$, $`R_2`$ are measurable functions of the frequency and the Bloch vector. A fluid in the gap has $`\varepsilon, \mu > 0`$ at every imaginary frequency $`i\xi`$, $`\xi > 0`$, with $`\varepsilon\mu`$ measurable and above a positive constant at high frequency and $`\varepsilon\mu\xi^2 \to 0`$ for $`\xi \to 0`$. For $`T > 0`$ the term $`n = 0`$ is the limit of the integral over the Bloch vectors for the frequency going to 0, and the existence of this limit at every distance is a hypothesis.

1. **Reflection (Lemma 2.1).** At every imaginary frequency $`i\xi`$, $`\xi > 0`$, the reflection operator of a body that supplies no energy, so that none comes out through the plane that bounds the gap, does not increase the norm of the amplitudes $`\sqrt{Y_j}\,e_j`$. Here $`e_j`$ is the electric field of the wave $`j`$ along the gap, and $`Y_j`$ its admittance. For body 1 this is also proved from Maxwell's equations, for continuously differentiable Bloch waves that are square integrable and vanish far below the gap, over a bounded period cell, and for an orthonormal family of waves in the gap with positive admittances.
2. **Attraction and energy (Theorems 3.1 and 3.2).** At every distance and temperature, in vacuum and in a uniform fluid, $`\mathcal F`$ lies between the free energy of two ideal mirrors and that of an ideal electric and an ideal magnetic mirror. $`\mathcal F`$ is differentiable, and the attractive pressure is at most that of two ideal mirrors at the same temperature. The mirrors reach these values.
3. **Equality (Proposition 3.3).** For finitely many waves with positive decay constants and contractions $`R_1`$, $`R_2`$, at one frequency and one Bloch vector, the contribution to the pressure equals that of ideal mirrors exactly if $`R_1`$ is unitary, $`R_2 = R_1^{-1}`$, and $`R_1`$ commutes with $`P`$.
4. **Repulsion (Theorem 3.4 and Proposition 3.5).** The repulsive pressure is at most that of an electric and a magnetic mirror at the distance $`d/2`$ and the same temperature. In vacuum at $`T = 0`$ this is 14 times the pressure $`\pi^2\hbar c/(240 d^4)`$ of Casimir. For bodies that are uniform along the gap the distance $`d`$ takes the place of $`d/2`$, and 7/8 that of 14.
5. **Fluids and numbers (Corollaries 3.6 and 3.7).** In a fluid with $`\varepsilon\mu \ge \varepsilon_0\mu_0`$ at all imaginary frequencies the values of vacuum are limits too, for uniform bodies also that of Proposition 3.5. The limits in vacuum are computed at $`T = 0`$, and those for the attraction also at large distance, up to explicit, exponentially small terms.
6. **Density of charges and filled textures (Theorem 4.1 and Corollary 4.2).** In vacuum, for bounded Hermitian response operators $`K_1`$ and $`K_2 \ge 0`$ that obey the sum rule and the bounds of (H5), the free energy is not below that of two loss-free plasmas with the densities of charges of the bodies, nor below that of two half-spaces filled with plasma of upper bounds of these densities. For two local, nonmagnetic bodies whose relative permittivities are bounded, real symmetric tensors that are at least 1, larger permittivities never give a higher free energy. Both results have two forms. In the first, the logarithm in the scattering formula is any function of the responses that changes by the published formula, and the scattering formula converges by hypothesis. The second is for $`\mathcal F`$ and passive bodies. In place of the convergence it asks for the limit of frequency 0 for $`T > 0`$ and for the identity of step 1 of the proof in the paper (`Represents`).

The guide in the [`lean` folder](lean/README.md) explains the definitions, lists what is assumed and what is not formalized, and says where a proof takes another route than the paper.

## Check it

```bash
cd lean
./scripts/check.sh
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
