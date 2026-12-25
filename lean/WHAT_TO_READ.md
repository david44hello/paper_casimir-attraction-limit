# What to read

## The short way

1. `CasimirCeiling/Paper/Main.lean` holds the compared theorems, in the order of the paper.
2. `CasimirCeiling/Defs/Main.lean` holds every definition that these theorems use.
3. `CLAIM_MAP.tsv` gives for each result of the paper the Lean name, the class (`PROVED`, `PROVED GIVEN` or `NOT FORMALIZED`) and a note on its form.

The proofs are in `CasimirCeiling/Proofs/`. All numbers are those of version 1 of the paper.

The comments above the compared theorems name the hypotheses, and the definitions that they name give the exact form. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## The objects

| Paper | Lean |
| --- | --- |
| The fluid in the gap, (H3) | `Fluid`: `ε(iξ), μ(iξ) > 0`, `εμ` measurable and above a positive constant at high frequency, `εμξ² → 0` for `ξ → 0`. The empty gap is `vacuum` |
| The common period, (H4) | `Period`: a basis of the reciprocal lattice and one fixed fundamental domain, for example the Brillouin zone. The energies can depend on this choice, see point 2 of the last section. A wave is a pair of a reciprocal vector `G` and a polarization |
| The amplitudes and `R₁`, `R₂` | `Amp`, the space ℓ² over the waves. `Body.refl ξ q` is a linear map on it, `entry` gives its matrix elements. They are measurable functions of `ξ` and `q` |
| A body supplies no energy, (H2) | `Body.passive`: `Re ⟨e, h⟩ ≥ 0` for the tangential fields on the plane that bounds the gap. This is a hypothesis on the reflection operator. `lemma_2_1_maxwell` starts from Maxwell's equations and the work done on the body and bounds the reflected amplitudes of one solution at a time. It does not give `Body.passive`, which would need a solution for every incoming amplitude |
| `P R₁ P R₂` and `det(1 - P R₁ P R₂)` | `roundTrip` and `fredholmDet`. The determinant is the sum over all finite sets of waves of the principal minors with alternating signs (von Koch). For finitely many waves it is the usual determinant (`fredholmDet_eq_det`) |
| `Re ln det` | `logDet`, the logarithm of the modulus |
| The free energy (H4), equation (2.1) | `freeEnergy`. `thermalSum` is `k_B T ∑'` for `T > 0` and the integral `ħ/(2π) ∫ dξ` for `T = 0`. For `T > 0` the term `n = 0` is a limit, and its existence at every distance is a hypothesis (`HasStaticLimit`) |
| The pressure `p = ∂F/∂d` | `pressure`. Theorem 3.2 also proves that the derivative exists |
| The values of ideal mirrors | `spectralSum` of the functions `mirrorEnergy`, `mixedEnergy`, `mirrorPressure`, `mixedPressure` of one decay constant. `theorem_3_1_mirrors`, `theorem_3_2_mirrors` and `theorem_3_4_mirrors` show that ideal mirrors have these values |

## What is proved

| Paper | Lean |
| --- | --- |
| Lemma 2.1 | `lemma_2_1`, and for one solution of Maxwell's equations `lemma_2_1_maxwell` |
| Convergence of the sums and integrals (Section 2, Limits) | `scattering_formula_converges`, `determinant_converges`, `ideal_values_converge` |
| Theorem 3.1 | `theorem_3_1`, `theorem_3_1_mirrors` |
| Theorem 3.2 | `theorem_3_2`, `theorem_3_2_mirrors` |
| Proposition 3.3 | `proposition_3_3` |
| Theorem 3.4, and the factor 14 | `theorem_3_4`, `theorem_3_4_mirrors`, `theorem_3_4_vacuum` |
| Proposition 3.5, and the factor 7/8 | `proposition_3_5`, `proposition_3_5_vacuum` |
| Corollary 3.6 | `corollary_3_6` |
| Corollary 3.7 | `corollary_3_7`, `corollary_3_7_number`, `corollary_3_7_large_distance` |
| Theorem 4.1 | `theorem_4_1`, and for the scattering formula `theorem_4_1_scattering` |
| Corollary 4.2 | `corollary_4_2`, and for the scattering formula `corollary_4_2_scattering` |

Theorems 3.1, 3.2, 3.4 and Proposition 3.5 are proved at one frequency and one Bloch vector for infinitely many waves, and then for every measure on the parameters (`WaveFamily.energy`, `WaveFamily.pressure`, `WaveFamily.uniform`). With `proposition_3_3`, this general form is what the remark on other wave fields at the end of Section 3 says, for contractions and positive decay constants, if the energy between ideal mirrors is finite at every distance. It is about such averages. That the bounds hold for the term `n = 0`, the limit of frequency zero, is proved for the electromagnetic model only, if this limit exists.

## A result of others that is a hypothesis

| Hypothesis | Source | Used by |
| --- | --- | --- |
| `ChangeFormula`, the change of the free energy with the response | E. M. Lifshitz and L. P. Pitaevskii, *Statistical Physics, Part 2*, § 80, quoted by O. Kenneth and I. Klich, Phys. Rev. Lett. 97, 160401 (2006), eq. 12 | Theorem 4.1 and Corollary 4.2 |

The source states the formula for a dielectric function and for the whole free energy. Theorem 4.1 needs it, as the paper does, for bounded response operators, which may be nonlocal, and for the part that depends on both bodies. `ChangeFormula` has this wider form. It is asked for only where it is needed: for the responses of two bodies on either side of a gap of positive width, with operators that are bounded below by positive numbers, as in (H5). `changeFormula_scalar` shows that it holds in a simple model, in which `M₀` is the multiplication by `ξ²/c²` and the two bodies do not interact. So it does not contradict the properties of `FreeOperator`. `theorem_4_1` and `corollary_4_2` are statements on `responseEnergy`, the scattering formula with a function `Λ` of the two responses in place of the logarithm. `Represents`, a hypothesis of `theorem_4_1_scattering` and `corollary_4_2_scattering`, says that the logarithm in the scattering formula equals the value of `Λ` for each pair of responses that is compared. In the paper this is step 1 of the proof, where `Λ` is a combination of the logarithms of four determinants, `ln det M₁₂ - ln det M₁ - ln det M₂ + ln det M₀`. These determinants do not occur in Lean. That they exist and give `Λ` is the reading of the paper, and no hypothesis says it. In the paper (H5) takes the place of (H2) in Section 4. The two scattering forms ask for passive bodies as well, `theorem_4_1` and `corollary_4_2` do not.

## Where a proof takes another route than the paper

1. **Theorem 3.1.** Two determinant inequalities of Hua's type take the place of traces and exterior powers.
2. **Theorem 3.2.** The matrix of step 4 gets additional columns `E` with `E E* = 2 (1 - W W*)`. So the argument of steps 6 to 8 works for all contractions, and the reduction to unitary operators (step 1), the singular value decomposition and the Cauchy-Binet formula are not needed. The formula of step 6 is the derivative of the trace of a projection.
3. **Proposition 3.3.** The same formula at `s = 0` gives all three conditions at once.
4. **Proposition 3.5.** The estimate for Theorem 3.4, applied to `R₁ R₂` with the decay `e^{-2κd}`.
5. **Infinitely many waves, and differentiation.** Functions that fall in `d` keep this property in the limit. The theorem of Borel and Carathéodory bounds the change of the derivative, in place of Vitali's theorem.

## What is not formalized

1. The derivation of the scattering formula. It defines the free energy. Also not the remarks of Section 2 on the normalization of the waves and on real frequencies.
2. That the choice of the zone does not matter. For real bodies the reflection operators at `q` and at `q + G` are the same after the change of labels `G' → G' + G` of the waves, so every fundamental domain gives the same free energy. `Body.refl` is given for every `q` of the plane, and Lean does not ask for this. For example, let both operators project onto one wave for `q` in one cell of the reciprocal lattice and be 0 for all other `q`. Then the free energy at `T = 0` is negative if this cell is the zone, and 0 if the zone is the cell shifted by a vector `G ≠ 0`. So `freeEnergy`, `pressure` and `responseEnergy` belong to the zone in `Period`. The theorems hold for each choice, and all bodies in one theorem have the same zone.
3. In Lemma 2.1: that the inequality for the work done in (H2) holds for a given material, and the mean over many cells. Fields that are not continuously differentiable up to the plane, and the form of the waves in the gap (step 3). In `lemma_2_1_maxwell` the waves are any orthonormal family of tangential fields with positive admittances. It is stated for body 1, below the gap; body 2 is the mirror image, as in the paper, and has no statement of its own. That every incoming wave has a reflected one is part of the scattering description, as in the paper. So the bound for the operator, `lemma_2_1`, rests on the hypothesis `Body.passive`.
4. That the derivatives for finitely many waves converge to the derivative for all waves (Section 2, Limits (a)). The library gets the limits of the pressure in another way, see above. Bodies without a common period, and bodies that touch the planes `z = 0` or `z = d` (Section 2, Limits (c) and (d)).
5. That bodies with a translation symmetry do not connect waves with different `G`. In Lean this is the definition `Body.Uniform`.
6. That the response is real in time, and that the determinants for `q` and `-q` are complex conjugates. The formula has the real part from the start.
7. In Corollaries 3.6 and 4.2 the Kramers–Kronig relation, which gives the condition `ε ≥ ε₀` for passive fluids and materials.
8. In Section 4: the sum rule itself, which is a hypothesis, and response operators and permittivities that are not bounded. That the operator `∇×∇× + ξ²/c²` on Bloch waves has the properties of `FreeOperator` (symmetric, at least `ξ²/c²`, onto), and the determinants of step 1 with their identity with the scattering formula. That the sums converge for given responses. Any upper bounds `m₁`, `m₂` of the densities take the place of the largest ones, in the comparison with half-spaces only. The remarks that (H5) does not follow from causality, and that Corollary 4.2 fails for magnetic bodies.
9. The remark after Proposition 3.3 on mirrors that turn the polarization, the example with a mass, sound, and the remarks after Corollary 3.7 on the constant for the repulsive pressure. Of these remarks only the two formulas for exchanged waves are proved (`exchange_logDet`, `hasDerivAt_exchange`).
10. Section 5 with its figures and tables, the appendix, and the estimates for real materials in the abstract and in the introduction.
