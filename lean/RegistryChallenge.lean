-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Limits on van der Waals and Casimir forces between passive bodies

The definitions and the compared theorems, with the numbers of the paper. This file imports Mathlib only and has open
proofs. The library in `CasimirCeiling/` proves the theorems, in `CasimirCeiling/Paper/Main.lean`.
An integral or a sum that does not converge has the value 0 in Lean. For passive bodies and `d > 0`,
`scattering_formula_converges` and `determinant_converges` show that this does not happen in the scattering formula, and
the structures and theorems of Section 4 ask for convergence. The sum in
`Body.passive` and the integral in `bodyWork` converge, too: their terms are products of square summable amplitudes and
of square integrable fields. A limit that does not exist has an arbitrary value in Lean. So for `T > 0` every theorem on
the free energy of general bodies asks for the limit `ξ → 0⁺` (`HasStaticLimit`, `ResponseConverges`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ComplexConjugate InnerProductSpace

namespace CasimirCeiling

/-! ### Waves, amplitudes and determinants -/

/-- The plane along the gap. Wave vectors `k`, `q`, `G` along the gap are points of it. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The two polarizations of light. -/
inductive Pol : Type
  /-- electric field along the gap -/
  | TE
  /-- magnetic field along the gap -/
  | TM
  deriving DecidableEq

instance : Fintype Pol := ⟨⟨[Pol.TE, Pol.TM], by decide⟩, fun x => by cases x <;> decide⟩

/-- Square summable complex amplitudes `(a_j)` of the waves `j ∈ ι`. -/
abbrev Amp (ι : Type*) : Type _ := lp (fun _ : ι => ℂ) 2

open scoped Classical in
/-- The matrix element `R_{ij} = ⟨e_i, R e_j⟩` of an operator on amplitudes. -/
def entry {ι : Type*} (R : Amp ι →ₗ[ℂ] Amp ι) (i j : ι) : ℂ :=
  (R (lp.single 2 j (1 : ℂ)) : ι → ℂ) i

/-- The matrix of one round trip, `P R₁ P R₂` with `P = diag p`, for contractions `R₁`, `R₂` and bounded `p`:
`(P R₁ P R₂)_{ij} = p_i ∑_k (R₁)_{ik} p_k (R₂)_{kj}`. -/
def roundTrip {ι : Type*} (p : ι → ℝ) (R₁ R₂ : Amp ι →ₗ[ℂ] Amp ι) (i j : ι) : ℂ :=
  (p i : ℂ) * ∑' k, entry R₁ i k * (p k : ℂ) * entry R₂ k j

open scoped Classical in
/-- The Fredholm determinant `det (1 - M)` of an infinite matrix, as the expansion in principal minors
`∑_S (-1)^|S| det M_S` over the finite sets `S` of waves. For finitely many waves it is the usual determinant. For the
round trips `P R₁ P R₂` of this file the sum converges absolutely, because `P` is of trace class and `R₁`, `R₂` are
contractions. -/
def fredholmDet {ι : Type*} (M : ι → ι → ℂ) : ℂ :=
  ∑' S : Finset ι, (-1) ^ S.card * (Matrix.of fun i j : S => M i j).det

/-- `Re ln det (1 - P R₁ P R₂) = ln |det (1 - P R₁ P R₂)|` for waves with the decay constants `κ_j` and a gap of width
`d`, `P = diag (e^{-κ_j d})`. Lean's logarithm of 0 is 0; `determinant_converges` shows that for passive bodies the
determinant is not 0 at almost every Bloch vector. -/
def logDet {ι : Type*} (κ : ι → ℝ) (R₁ R₂ : Amp ι →ₗ[ℂ] Amp ι) (d : ℝ) : ℝ :=
  Real.log ‖fredholmDet (roundTrip (fun j => Real.exp (-(κ j * d))) R₁ R₂)‖

/-! ### The gap, the lattice and the bodies -/

/-- (H3) The homogeneous, isotropic, local fluid in the gap, by its permittivity `ε(iξ) > 0` and permeability
`μ(iξ) > 0` at every `ξ > 0`. -/
structure Fluid where
  /-- permittivity at the imaginary frequency `iξ` -/
  ε : ℝ → ℝ
  /-- permeability at the imaginary frequency `iξ` -/
  μ : ℝ → ℝ
  ε_pos : ∀ ξ, 0 < ξ → 0 < ε ξ
  μ_pos : ∀ ξ, 0 < ξ → 0 < μ ξ
  /-- `ε μ` is a measurable function of the frequency, so that integrals over `ξ` make sense -/
  measurable_mul : Measurable fun ξ => ε ξ * μ ξ
  /-- at high frequency `ε μ` stays above a positive constant -/
  high : ∃ c > 0, ∃ ξ₀, ∀ ξ, ξ₀ ≤ ξ → c ≤ ε ξ * μ ξ
  /-- `ε μ ξ² → 0` for `ξ → 0` -/
  low : Tendsto (fun ξ => ε ξ * μ ξ * ξ ^ 2) (𝓝[>] 0) (𝓝 0)

/-- The decay constant `κ = √(k² + ε μ ξ²)` of a wave in the gap with the wave vector `k` along the gap. -/
def Fluid.decay (F : Fluid) (ξ : ℝ) (k : Plane) : ℝ := √(‖k‖ ^ 2 + F.ε ξ * F.μ ξ * ξ ^ 2)

/-- The smallest decay constant `κ₀ = √(ε μ) ξ` at `ξ ≥ 0`. -/
def Fluid.decayMin (F : Fluid) (ξ : ℝ) : ℝ := √(F.ε ξ * F.μ ξ * ξ ^ 2)

/-- The admittance `Y₀` of a wave in the gap at `ξ > 0`: `κ / (μ ξ)` for TE and `ε ξ / κ` for TM. -/
def Fluid.admittance (F : Fluid) (ξ : ℝ) (k : Plane) : Pol → ℝ
  | .TE => F.decay ξ k / (F.μ ξ * ξ)
  | .TM => F.ε ξ * ξ / F.decay ξ k

/-- The common period of the two bodies along the gap, by its reciprocal lattice and one fixed zone. -/
structure Period where
  /-- a basis of the reciprocal lattice -/
  basis : Module.Basis (Fin 2) ℝ Plane
  /-- One fixed fundamental domain of the reciprocal lattice, for example the Brillouin zone. All integrals over
  the Bloch vector run over this set. It is not asked that the reflection operators at `q` and at `q + G` agree
  after the change of labels of the waves, as they do for real bodies. Without this the free energy and the
  pressure can depend on the choice of the set. The theorems hold for each choice. -/
  zone : Set Plane
  isFundamental : IsAddFundamentalDomain (Submodule.span ℤ (Set.range basis)) zone volume

/-- The reciprocal lattice: all vectors `G`. -/
abbrev Period.recip (L : Period) : Type := Submodule.span ℤ (Set.range L.basis)

/-- The lattice of the common periods of the two bodies in real space: all `a` with `a · G ∈ 2πℤ` for every `G`. -/
def Period.lattice (L : Period) : AddSubgroup Plane where
  carrier := {a | ∀ G : L.recip, ∃ n : ℤ, inner ℝ a (G : Plane) = 2 * Real.pi * n}
  zero_mem' G := ⟨0, by rw [inner_zero_left, Int.cast_zero, mul_zero]⟩
  add_mem' {a b} ha hb G := by
    obtain ⟨m, hm⟩ := ha G
    obtain ⟨n, hn⟩ := hb G
    exact ⟨m + n, by rw [inner_add_left, hm, hn, Int.cast_add, mul_add]⟩
  neg_mem' {a} ha G := by
    obtain ⟨m, hm⟩ := ha G
    exact ⟨-m, by rw [inner_neg_left, hm, Int.cast_neg, mul_neg]⟩

/-- The waves in the gap at a fixed Bloch vector: `j = (G, polarization)`. -/
abbrev Period.Wave (L : Period) : Type := L.recip × Pol

/-- The decay constant `κ_j` of the wave `j = (G, polarization)` at the Bloch vector `q`; its wave vector is
`q + G`. -/
def Period.decay (L : Period) (F : Fluid) (ξ : ℝ) (q : Plane) (j : L.Wave) : ℝ :=
  F.decay ξ (q + (j.1 : Plane))

/-- The admittance `Y₀` of the wave `j` at the Bloch vector `q`. -/
def Period.admittance (L : Period) (F : Fluid) (ξ : ℝ) (q : Plane) (j : L.Wave) : ℝ :=
  F.admittance ξ (q + (j.1 : Plane)) j.2

/-- One body in the scattering formula, with (H2) as the passivity on the plane that bounds the gap.
This passivity is a hypothesis on the reflection operator. `lemma_2_1_maxwell` bounds the reflected amplitudes of one
solution of Maxwell's equations at a time. It does not derive the passivity, which would need a solution for every
incoming amplitude. `refl ξ q` maps the
amplitudes `a = Y₀^{1/2} e_in` of the waves that fall on the body to the amplitudes `b = Y₀^{1/2} e_refl` of the
reflected waves. The tangential fields on the plane that bounds the gap are `e = Y₀^{-1/2} (a + b)` and `h = Y₀^{1/2}
(a - b)`. The body supplies no energy: `Re ⟨e, h⟩ ≥ 0`. In each term the factors `Y₀^{±1/2}` cancel, so the sum
converges. -/
structure Body (F : Fluid) (L : Period) where
  /-- the reflection operator at the imaginary frequency `iξ` and the Bloch vector `q` -/
  refl : ℝ → Plane → Amp L.Wave →ₗ[ℂ] Amp L.Wave
  /-- passivity on the plane that bounds the gap -/
  passive : ∀ ξ, 0 < ξ → ∀ q, ∀ a : Amp L.Wave,
    0 ≤ (∑' j, conj (((√(L.admittance F ξ q j))⁻¹ : ℂ) * (a j + refl ξ q a j)) *
      ((√(L.admittance F ξ q j) : ℂ) * (a j - refl ξ q a j))).re
  /-- the matrix elements are measurable functions of `ξ` and `q`, so that the integrals make sense -/
  measurable_entry : ∀ i j, Measurable fun x : ℝ × Plane => entry (refl x.1 x.2) i j

/-! ### Energy -/

/-- The mean over the Bloch vectors, `∫_B d²q / (2π)² g(q)`. -/
def Period.mean (L : Period) (g : Plane → ℝ) : ℝ := (2 * Real.pi)⁻¹ ^ 2 * ∫ q in L.zone, g q

/-- The constants of nature that enter. -/
structure Constants where
  /-- reduced Planck constant -/
  hbar : ℝ
  /-- Boltzmann constant -/
  kB : ℝ
  hbar_pos : 0 < hbar
  kB_pos : 0 < kB

/-- The frequencies `ξ_n = 2π n k_B T / ħ`. -/
def Constants.freq (C : Constants) (T : ℝ) (n : ℕ) : ℝ := 2 * Real.pi * n * C.kB * T / C.hbar

/-- `k_B T ∑'_n s(ξ_n)` for `T > 0`, where the prime gives `n = 0` the weight `1/2` and `s₀` is the term `n = 0`. At
`T = 0` it is the integral `ħ/(2π) ∫_0^∞ s(ξ) dξ`. -/
def Constants.thermalSum (C : Constants) (T : ℝ) (s₀ : ℝ) (s : ℝ → ℝ) : ℝ :=
  if T = 0 then C.hbar / (2 * Real.pi) * ∫ ξ in Ioi (0 : ℝ), s ξ
  else C.kB * T * (s₀ / 2 + ∑' n : ℕ, s (C.freq T (n + 1)))

/-- `∫_B d²q/(2π)² Re ln det (1 - P R₁ P R₂)` at the frequency `iξ`, for two bodies at the distance `d`. -/
def zoneLogDet {F : Fluid} {L : Period} (B₁ B₂ : Body F L) (d ξ : ℝ) : ℝ :=
  L.mean fun q => logDet (L.decay F ξ q) (B₁.refl ξ q) (B₂.refl ξ q) d

/-- The term `n = 0`: the limit `ξ → 0⁺` of the integral over `q`, if it exists (`HasStaticLimit`). -/
def staticLogDet {F : Fluid} {L : Period} (B₁ B₂ : Body F L) (d : ℝ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (zoneLogDet B₁ B₂ d)

/-- Part of (H4) for `T > 0`: at every distance the integral over `q` has a limit for `ξ → 0⁺`. -/
def HasStaticLimit {F : Fluid} {L : Period} (B₁ B₂ : Body F L) : Prop :=
  ∀ d, 0 < d → ∃ ℓ, Tendsto (zoneLogDet B₁ B₂ d) (𝓝[>] 0) (𝓝 ℓ)

/-- (H4) The scattering formula: the interaction free energy per area of two bodies at the distance `d` and the
temperature `T`. -/
def freeEnergy (C : Constants) {F : Fluid} {L : Period} (B₁ B₂ : Body F L) (T d : ℝ) : ℝ :=
  C.thermalSum T (staticLogDet B₁ B₂ d) (zoneLogDet B₁ B₂ d)

/-- The attractive pressure `p(d) = ∂F/∂d`, the mean force per area of the gap. `theorem_3_2` proves that the
derivative exists. -/
def pressure (C : Constants) {F : Fluid} {L : Period} (B₁ B₂ : Body F L) (T d : ℝ) : ℝ :=
  deriv (freeEnergy C B₁ B₂ T) d

/-- `k_B T ∑'_n ∫_B d²q/(2π)² ∑_j g(κ_j)`, the form that all limits of Section 3 have. The term `n = 0` is taken at `ξ
= 0`. -/
def spectralSum (C : Constants) (F : Fluid) (L : Period) (T : ℝ) (g : ℝ → ℝ) : ℝ :=
  C.thermalSum T (L.mean fun q => ∑' j, g (L.decay F 0 q j)) fun ξ => L.mean fun q => ∑' j, g (L.decay F ξ q j)

/-- One wave between two ideal mirrors, for `κ, d > 0`: `ln (1 - e^{-2κd})`. -/
def mirrorEnergy (d κ : ℝ) : ℝ := Real.log (1 - Real.exp (-(2 * κ * d)))

/-- One wave between an ideal electric and an ideal magnetic mirror: `ln (1 + e^{-2κd})`. -/
def mixedEnergy (d κ : ℝ) : ℝ := Real.log (1 + Real.exp (-(2 * κ * d)))

/-- The derivative of `mirrorEnergy` with respect to `d`, for `κ, d > 0`: `2κ / (e^{2κd} - 1)`. -/
def mirrorPressure (d κ : ℝ) : ℝ := 2 * κ / (Real.exp (2 * κ * d) - 1)

/-- Minus the derivative of `mixedEnergy` with respect to `d`: `2κ / (e^{2κd} + 1)`. -/
def mixedPressure (d κ : ℝ) : ℝ := 2 * κ / (Real.exp (2 * κ * d) + 1)

/-- Bodies that are uniform along the gap: waves with different `G` are not connected. -/
def Body.Uniform {F : Fluid} {L : Period} (B : Body F L) : Prop :=
  ∀ ξ, 0 < ξ → ∀ q, ∀ i j : L.Wave, i.1 ≠ j.1 → entry (B.refl ξ q) i j = 0

/-- The empty gap, `ε = ε₀` and `μ = μ₀`. -/
def vacuum (ε₀ μ₀ : ℝ) (hε : 0 < ε₀) (hμ : 0 < μ₀) : Fluid where
  ε _ := ε₀
  μ _ := μ₀
  ε_pos _ _ := hε
  μ_pos _ _ := hμ
  measurable_mul := measurable_const
  high := ⟨ε₀ * μ₀, mul_pos hε hμ, 0, fun _ _ => le_rfl⟩
  low := ((continuous_const.mul (continuous_pow 2)).tendsto' 0 0
    (mul_eq_zero_of_right _ (zero_pow two_ne_zero))).mono_left nhdsWithin_le_nhds

/-- The speed of light in the empty gap. -/
def lightSpeed (ε₀ μ₀ : ℝ) : ℝ := (√(ε₀ * μ₀))⁻¹

/-- An ideal electric mirror, `R = -1`: the tangential electric field vanishes. -/
def electricMirror (F : Fluid) (L : Period) : Body F L where
  refl _ _ := -LinearMap.id
  passive ξ _ q a := le_of_eq (by
    have h : ∀ j, conj (((√(L.admittance F ξ q j))⁻¹ : ℂ) * (a j + (-LinearMap.id : Amp L.Wave →ₗ[ℂ] Amp L.Wave) a j)) *
        ((√(L.admittance F ξ q j) : ℂ) * (a j - (-LinearMap.id : Amp L.Wave →ₗ[ℂ] Amp L.Wave) a j)) = 0 := fun j => by
      rw [show a j + (-LinearMap.id : Amp L.Wave →ₗ[ℂ] Amp L.Wave) a j = 0 from add_neg_cancel (a j), mul_zero, map_zero,
        zero_mul]
    rw [tsum_congr h, tsum_zero, Complex.zero_re])
  measurable_entry _ _ := measurable_const

/-- An ideal magnetic mirror, `R = 1`: the tangential magnetic field vanishes. -/
def magneticMirror (F : Fluid) (L : Period) : Body F L where
  refl _ _ := LinearMap.id
  passive ξ _ q a := le_of_eq (by
    have h : ∀ j, conj (((√(L.admittance F ξ q j))⁻¹ : ℂ) * (a j + (LinearMap.id : Amp L.Wave →ₗ[ℂ] Amp L.Wave) a j)) *
        ((√(L.admittance F ξ q j) : ℂ) * (a j - (LinearMap.id : Amp L.Wave →ₗ[ℂ] Amp L.Wave) a j)) = 0 := fun j => by
      rw [show a j - (LinearMap.id : Amp L.Wave →ₗ[ℂ] Amp L.Wave) a j = 0 from sub_self (a j), mul_zero, mul_zero]
    rw [tsum_congr h, tsum_zero, Complex.zero_re])
  measurable_entry _ _ := measurable_const

/-! ### Fields in a body, for Lemma 2.1 -/

/-- A vector field with three complex components, as a function of the place `x` along the gap and the height `z`. -/
abbrev VectorField : Type := Plane → ℝ → Fin 3 → ℂ

/-- The derivative of one component of a differentiable field along the `i`-th direction of the plane, `i = 0, 1`. -/
def partialPlane (i : Fin 2) (f : VectorField) (k : Fin 3) (x : Plane) (z : ℝ) : ℂ :=
  deriv (fun s : ℝ => f (x + s • EuclideanSpace.single i 1) z k) 0

/-- The derivative of one component of a differentiable field with respect to the height. -/
def partialHeight (f : VectorField) (k : Fin 3) (x : Plane) (z : ℝ) : ℂ := deriv (fun s : ℝ => f x s k) z

/-- The curl of a differentiable field. -/
def curl (f : VectorField) (x : Plane) (z : ℝ) : Fin 3 → ℂ :=
  ![partialPlane 1 f 2 x z - partialHeight f 1 x z,
    partialHeight f 0 x z - partialPlane 0 f 2 x z,
    partialPlane 0 f 1 x z - partialPlane 1 f 0 x z]

/-- `f* · g` at one point. -/
def dotConj (f g : Fin 3 → ℂ) : ℂ := ∑ k, conj (f k) * g k

/-- A solution of Maxwell's equations at the imaginary frequency `iξ` below the plane `z = 0`: `∇×E = -ξB` and `∇×H =
ξD`. The fields `E` and `H` are continuously differentiable, they are Bloch waves for the lattice `Γ` of periods with
the phase `φ`, and they vanish for `z → -∞`. All four fields are square integrable over one period cell `S` and `z <
0`. -/
structure MaxwellSolution (Γ : AddSubgroup Plane) (S : Set Plane) (ξ : ℝ) (φ : Γ → ℂ) (E H D B : VectorField) :
    Prop where
  smooth_E : ContDiff ℝ 1 fun p : Plane × ℝ => E p.1 p.2
  smooth_H : ContDiff ℝ 1 fun p : Plane × ℝ => H p.1 p.2
  faraday : ∀ x z, z < 0 → curl E x z = fun k => -(ξ : ℂ) * B x z k
  ampere : ∀ x z, z < 0 → curl H x z = fun k => (ξ : ℂ) * D x z k
  phase : ∀ g, ‖φ g‖ = 1
  bloch_E : ∀ (g : Γ) x z, E (x + g) z = fun k => φ g * E x z k
  bloch_H : ∀ (g : Γ) x z, H (x + g) z = fun k => φ g * H x z k
  decay_E : ∀ x, Tendsto (E x) atBot (𝓝 0)
  decay_H : ∀ x, Tendsto (H x) atBot (𝓝 0)
  square_E : ∀ k, MemLp (fun p : Plane × ℝ => E p.1 p.2 k) 2 ((volume.restrict S).prod (volume.restrict (Iio 0)))
  square_H : ∀ k, MemLp (fun p : Plane × ℝ => H p.1 p.2 k) 2 ((volume.restrict S).prod (volume.restrict (Iio 0)))
  square_D : ∀ k, MemLp (fun p : Plane × ℝ => D p.1 p.2 k) 2 ((volume.restrict S).prod (volume.restrict (Iio 0)))
  square_B : ∀ k, MemLp (fun p : Plane × ℝ => B p.1 p.2 k) 2 ((volume.restrict S).prod (volume.restrict (Iio 0)))

/-- The work that the fields do on the body, up to a positive factor, `Re ⟨F, M(iξ) F⟩ = Re ∫ (E*·D + H*·B)` over one
period cell and `z < 0`. (H2) says that it is not negative. -/
def bodyWork (S : Set Plane) (E H D B : VectorField) : ℝ :=
  (∫ p, dotConj (E p.1 p.2) (D p.1 p.2) + dotConj (H p.1 p.2) (B p.1 p.2)
    ∂(volume.restrict S).prod (volume.restrict (Iio (0 : ℝ)))).re

/-- The tangential electric field on the plane `z = 0`. -/
def tangentialE (E : VectorField) (x : Plane) : EuclideanSpace ℂ (Fin 2) := !₂[E x 0 0, E x 0 1]

/-- The tangential field `h = ẑ × H` on the plane `z = 0`. -/
def tangentialH (H : VectorField) (x : Plane) : EuclideanSpace ℂ (Fin 2) := !₂[-H x 0 1, H x 0 0]

/-! ### The response to a vector potential, for Theorem 4.1 and Corollary 4.2 -/

/-- Points of space: a point of the plane along the gap and a height `z`. -/
abbrev Space : Type := Plane × ℝ

/-- Vector fields with three complex components, square integrable over one period cell and all heights. A Bloch wave
with the vector `q` is written as `e^{i q x}` times such a field. -/
abbrev Field (cell : Set Plane) : Type :=
  Lp (EuclideanSpace ℂ (Fin 3)) 2 ((volume.restrict cell).prod (volume : Measure ℝ))

/-- The operator `M₀ = ∇×∇× + ξ²/c²` in the empty gap at the frequency `iξ` and the Bloch vector `q`, on its domain.
Only these properties are used: it is symmetric, at least `ξ²/c²`, and maps its domain onto all fields. That the
operator of the paper has them is not proved here. -/
structure FreeOperator (L : Period) (cell : Set Plane) (c : ℝ) where
  /-- `cell` is one bounded period cell of the two bodies -/
  isCell : IsAddFundamentalDomain L.lattice cell volume
  bounded : Bornology.IsBounded cell
  /-- the domain -/
  dom : ℝ → Plane → Submodule ℂ (Field cell)
  /-- the operator -/
  op : ∀ ξ q, dom ξ q →ₗ[ℂ] Field cell
  symmetric : ∀ ξ q (u v : dom ξ q), ⟪op ξ q u, (v : Field cell)⟫_ℂ = ⟪(u : Field cell), op ξ q v⟫_ℂ
  lower : ∀ ξ q (u : dom ξ q), (ξ / c) ^ 2 * ‖(u : Field cell)‖ ^ 2 ≤ (⟪(u : Field cell), op ξ q u⟫_ℂ).re
  onto : ∀ ξ, 0 < ξ → ∀ q, Function.Surjective (op ξ q)
  speed_pos : 0 < c

section Response
variable {L : Period} {cell : Set Plane} {c : ℝ}

/-- `M₀ + μ₀ K` is bounded below by a positive number and has a bounded inverse, (H5). -/
def FreeOperator.Invertible (M : FreeOperator L cell c) (μ₀ ξ : ℝ) (q : Plane) (K : Field cell →L[ℂ] Field cell) : Prop :=
  ∃ b > 0, (∀ u : M.dom ξ q, b * ‖(u : Field cell)‖ ^ 2 ≤
      (⟪(u : Field cell), M.op ξ q u + (μ₀ : ℂ) • K u⟫_ℂ).re) ∧
    ∀ f, ∃ u : M.dom ξ q, M.op ξ q u + (μ₀ : ℂ) • K u = f

/-- `G = (M₀ + μ₀ K)⁻¹`, where `M₀ + μ₀ K` is invertible in the sense of `Invertible`. -/
def FreeOperator.IsInverse (M : FreeOperator L cell c) (μ₀ ξ : ℝ) (q : Plane) (K G : Field cell →L[ℂ] Field cell) : Prop :=
  ∀ f, ∃ u : M.dom ξ q, (u : Field cell) = G f ∧ M.op ξ q u + (μ₀ : ℂ) • K u = f

/-- The real part of the trace `Tr (A δ)` for `δ ≥ 0`, written symmetrically as `Tr (δ^{1/2} A δ^{1/2})` in an
orthonormal basis. -/
def traceWith {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {I : Type*}
    (b : HilbertBasis I ℂ H) (A δ : H →L[ℂ] H) : ℝ :=
  ∑' i, (⟪CFC.sqrt δ (b i), A (CFC.sqrt δ (b i))⟫_ℂ).re

/-- The sum in `traceWith` converges. -/
def TraceConverges {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {I : Type*}
    (b : HilbertBasis I ℂ H) (A δ : H →L[ℂ] H) : Prop :=
  Summable fun i => (⟪CFC.sqrt δ (b i), A (CFC.sqrt δ (b i))⟫_ℂ).re

/-- The operator acts only in the region `S`: it does not see fields that vanish in `S`, and its values vanish
outside. -/
def ActsIn (K : Field cell →L[ℂ] Field cell) (S : Set Space) : Prop :=
  (∀ u : Field cell, (∀ᵐ x ∂(volume.restrict cell).prod (volume : Measure ℝ), x ∈ S → u x = 0) → K u = 0) ∧
    ∀ u : Field cell, ∀ᵐ x ∂(volume.restrict cell).prod (volume : Measure ℝ), x ∉ S → K u x = 0

/-- The place of body 1, `z < 0`. -/
def below : Set Space := {x | x.2 < 0}

/-- The place of body 2, `z > d`. -/
def above (d : ℝ) : Set Space := {x | d < x.2}

/-- The published input of Theorem 4.1 (Lifshitz and Pitaevskii, Statistical Physics, Part 2, § 80, quoted by Kenneth
and Klich, Phys. Rev. Lett. 97, 160401 (2006), eq. 12), at one frequency, one Bloch vector and the distance `d > 0`.
`Λ` is a real function of the responses of body 1 in `z < 0` and of body 2 in `z > d`. In the paper it is the
logarithm in the scattering formula, written as `ln det M₁₂ - ln det M₁ - ln det M₂ + ln det M₀`. These determinants
do not occur here: the hypothesis says only how `Λ` changes. The operators are bounded below by positive numbers, as
in (H5). When the response `K` of one body is raised along a straight path by `δ ≥ 0`, and `K'` is the response of the
other body, `Λ` changes at the rate `μ₀ Tr [(M₁₂⁻¹ - M⁻¹) δ]`, and this trace converges. -/
def ChangeFormula (M : FreeOperator L cell c) (μ₀ ξ : ℝ) (q : Plane) (d : ℝ) {I : Type*}
    (b : HilbertBasis I ℂ (Field cell))
    (Λ : (Field cell →L[ℂ] Field cell) → (Field cell →L[ℂ] Field cell) → ℝ) : Prop :=
  0 < d → ∀ K K' δ G G₁₂ : Field cell →L[ℂ] Field cell, IsSelfAdjoint K → IsSelfAdjoint K' → 0 ≤ δ → ∀ s ∈ Icc (0 : ℝ) 1,
    M.Invertible μ₀ ξ q (K + (s : ℂ) • δ) → M.Invertible μ₀ ξ q K' → M.Invertible μ₀ ξ q (K + (s : ℂ) • δ + K') →
    M.IsInverse μ₀ ξ q (K + (s : ℂ) • δ) G → M.IsInverse μ₀ ξ q (K + (s : ℂ) • δ + K') G₁₂ →
      (ActsIn K below → ActsIn δ below → ActsIn K' (above d) → TraceConverges b (G₁₂ - G) δ ∧
        HasDerivWithinAt (fun r : ℝ => Λ (K + (r : ℂ) • δ) K') (μ₀ * traceWith b (G₁₂ - G) δ) (Icc 0 1) s) ∧
      (ActsIn K (above d) → ActsIn δ (above d) → ActsIn K' below → TraceConverges b (G₁₂ - G) δ ∧
        HasDerivWithinAt (fun r : ℝ => Λ K' (K + (r : ℂ) • δ)) (μ₀ * traceWith b (G₁₂ - G) δ) (Icc 0 1) s)

/-- Multiplication by the real tensor field `χ`. -/
def IsMultiplication (A : Field cell →L[ℂ] Field cell) (χ : Space → Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ u : Field cell, ∀ᵐ x ∂(volume.restrict cell).prod (volume : Measure ℝ),
    A u x = Matrix.toEuclideanLin ((χ x).map Complex.ofReal) (u x)

/-- `∫_B d²q/(2π)² Λ(K₁, K₂)` at the frequency `iξ`. -/
def responseMean (L : Period)
    (Λ : ℝ → Plane → (Field cell →L[ℂ] Field cell) → (Field cell →L[ℂ] Field cell) → ℝ)
    (K₁ K₂ : ℝ → Plane → Field cell →L[ℂ] Field cell) (ξ : ℝ) : ℝ :=
  L.mean fun q => Λ ξ q (K₁ ξ q) (K₂ ξ q)

/-- The scattering formula (H4) as a function of the responses of the two bodies, if it converges
(`ResponseConverges`). -/
def responseEnergy (C : Constants) (L : Period)
    (Λ : ℝ → Plane → (Field cell →L[ℂ] Field cell) → (Field cell →L[ℂ] Field cell) → ℝ)
    (K₁ K₂ : ℝ → Plane → Field cell →L[ℂ] Field cell) (T : ℝ) : ℝ :=
  C.thermalSum T (limUnder (𝓝[>] 0) (responseMean L Λ K₁ K₂)) (responseMean L Λ K₁ K₂)

/-- (H4) in terms of the responses, as a hypothesis: at every `ξ > 0` and `q` the logarithm `ln |det (1 - P R₁ P R₂)|`
for the reflection operators of the two bodies equals `Λ K₁ K₂`, the value of the given function `Λ`. In the paper `Λ`
is `ln det M₁₂ - ln det M₁ - ln det M₂ + ln det M₀`, and this equality is step 1 of the proof of Theorem 4.1. The four
determinants are not defined here. That they exist and give `Λ` is the reading of the paper. -/
def Represents {F : Fluid} {L : Period} (B₁ B₂ : Body F L) (d : ℝ)
    (Λ : ℝ → Plane → (Field cell →L[ℂ] Field cell) → (Field cell →L[ℂ] Field cell) → ℝ)
    (K₁ K₂ : ℝ → Plane → Field cell →L[ℂ] Field cell) : Prop :=
  ∀ ξ, 0 < ξ → ∀ q, logDet (L.decay F ξ q) (B₁.refl ξ q) (B₂.refl ξ q) d = Λ ξ q (K₁ ξ q) (K₂ ξ q)

/-- The scattering formula converges absolutely for these responses: the integral over the Brillouin zone at every `ξ
> 0`, the integral over `ξ` if `T = 0`, and if `T > 0` the sum over `n ≥ 1` and the limit `ξ → 0⁺` that defines the
term `n = 0`. -/
def ResponseConverges (C : Constants) (L : Period)
    (Λ : ℝ → Plane → (Field cell →L[ℂ] Field cell) → (Field cell →L[ℂ] Field cell) → ℝ)
    (K₁ K₂ : ℝ → Plane → Field cell →L[ℂ] Field cell) (T : ℝ) : Prop :=
  (∀ ξ, 0 < ξ → IntegrableOn (fun q => Λ ξ q (K₁ ξ q) (K₂ ξ q)) L.zone) ∧
    (T = 0 → IntegrableOn (responseMean L Λ K₁ K₂) (Ioi 0)) ∧
    (0 < T → (Summable fun n : ℕ => responseMean L Λ K₁ K₂ (C.freq T (n + 1))) ∧
      ∃ ℓ, Tendsto (responseMean L Λ K₁ K₂) (𝓝[>] 0) (𝓝 ℓ))

end Response

/-! ### Sections 2 and 3 -/

section Limits
variable (C : Constants) {F : Fluid} {L : Period} {T d : ℝ}

/-- **Lemma 2.1.** At every `ξ > 0` and every Bloch vector the reflection operator of a body that supplies no energy
is a contraction. That the body supplies no energy is the field `passive` of `Body`, on the plane that bounds the gap.
`lemma_2_1_maxwell` is the bound for one solution of Maxwell's equations. -/
theorem lemma_2_1 (B : Body F L) {ξ : ℝ} (hξ : 0 < ξ) (q : Plane) (a : Amp L.Wave) : ‖B.refl ξ q a‖ ≤ ‖a‖ := by
  sorry

/-- **Lemma 2.1 for one solution of Maxwell's equations, with (H2).** `S` is a bounded period cell of the countable
lattice `Γ` of periods, and `ξ > 0`. `E`, `H`, `D`, `B` solve Maxwell's equations at the frequency `iξ` in body 1, `z
< 0`, in the sense of `MaxwellSolution`: `E` and `H` are continuously differentiable Bloch waves that vanish for `z →
-∞`, and all four fields are square integrable. The body supplies no energy, `Re ∫ (E*·D + H*·B) ≥ 0`. The waves in
the gap have the tangential fields `u_j`, orthonormal over the cell, and positive admittances `Y_j`. If on the plane
`z = 0` the tangential fields are those of incoming waves with the amplitudes `a` and reflected waves with the
amplitudes `b`, `e = ∑ Y_j^{-1/2} (a_j + b_j) u_j` and `h = ∑ Y_j^{1/2} (a_j - b_j) u_j`, then `‖b‖ ≤ ‖a‖`. -/
theorem lemma_2_1_maxwell {Γ : AddSubgroup Plane} [Countable Γ] {S : Set Plane}
    (hS : IsAddFundamentalDomain Γ S volume) (hb : Bornology.IsBounded S) {ξ : ℝ} (hξ : 0 < ξ) {φ : Γ → ℂ}
    {E H D B : VectorField} (hM : MaxwellSolution Γ S ξ φ E H D B) (hP : 0 ≤ bodyWork S E H D B)
    {ι : Type*} {u : ι → Lp (EuclideanSpace ℂ (Fin 2)) 2 (volume.restrict S)} (hu : Orthonormal ℂ u) {Y : ι → ℝ}
    (hY : ∀ j, 0 < Y j) {a b : Amp ι} {e h : Lp (EuclideanSpace ℂ (Fin 2)) 2 (volume.restrict S)}
    (hE : ∀ᵐ x ∂volume.restrict S, e x = tangentialE E x) (hH : ∀ᵐ x ∂volume.restrict S, h x = tangentialH H x)
    (he : HasSum (fun j => ((√(Y j))⁻¹ * (a j + b j) : ℂ) • u j) e)
    (hh : HasSum (fun j => (√(Y j) * (a j - b j) : ℂ) • u j) h) : ‖b‖ ≤ ‖a‖ := by
  sorry

/-- The sums and integrals in the scattering formula converge for passive bodies at every distance `d > 0`: the
integral over the Brillouin zone at every `ξ > 0`, the sum over `n ≥ 1` for `T > 0`, and the integral over `ξ > 0` for
`T = 0`. -/
theorem scattering_formula_converges (B₁ B₂ : Body F L) (hd : 0 < d) :
    (∀ ξ, 0 < ξ → IntegrableOn (fun q => logDet (L.decay F ξ q) (B₁.refl ξ q) (B₂.refl ξ q) d) L.zone) ∧
      (0 < T → Summable fun n : ℕ => zoneLogDet B₁ B₂ d (C.freq T (n + 1))) ∧
      IntegrableOn (zoneLogDet B₁ B₂ d) (Ioi 0) := by
  sorry

open scoped Classical in
/-- The determinant in the scattering formula exists. For passive bodies, `ξ > 0`, `d > 0` and almost every `q`: the
sums in the matrix elements of `P R₁ P R₂` and the sum over the principal minors converge absolutely, and the
determinant is not 0. -/
theorem determinant_converges (B₁ B₂ : Body F L) {ξ : ℝ} (hξ : 0 < ξ) (hd : 0 < d) :
    ∀ᵐ q ∂volume.restrict L.zone,
      (∀ i j, Summable fun k => ‖entry (B₁.refl ξ q) i k * (Real.exp (-(L.decay F ξ q k * d)) : ℂ) *
        entry (B₂.refl ξ q) k j‖) ∧
      (Summable fun S : Finset L.Wave => ‖(Matrix.of fun i j : S => roundTrip (fun j =>
        Real.exp (-(L.decay F ξ q j * d))) (B₁.refl ξ q) (B₂.refl ξ q) i j).det‖) ∧
      fredholmDet (roundTrip (fun j => Real.exp (-(L.decay F ξ q j * d))) (B₁.refl ξ q) (B₂.refl ξ q)) ≠ 0 := by
  sorry

/-- The values of ideal mirrors exist: for `d > 0` and each of the four functions `g` of the decay constant the sum
over the waves converges for almost every `q`, the integral over `q` at every `ξ ≥ 0`, the sum over `n ≥ 1` for
`T > 0`, and the integral over `ξ > 0` for `T = 0`. -/
theorem ideal_values_converge (F : Fluid) (L : Period) (hd : 0 < d) {g : ℝ → ℝ}
    (hg : g = mirrorEnergy d ∨ g = mixedEnergy d ∨ g = mirrorPressure d ∨ g = mixedPressure d) :
    (∀ ξ, 0 ≤ ξ → (∀ᵐ q ∂volume.restrict L.zone, Summable fun j => g (L.decay F ξ q j)) ∧
        IntegrableOn (fun q => ∑' j, g (L.decay F ξ q j)) L.zone) ∧
      (0 < T → Summable fun n : ℕ => L.mean fun q => ∑' j, g (L.decay F (C.freq T (n + 1)) q j)) ∧
      IntegrableOn (fun ξ => L.mean fun q => ∑' j, g (L.decay F ξ q j)) (Ioi 0) := by
  sorry

/-- **Theorem 3.1.** The interaction free energy lies between that of two ideal mirrors and that of an ideal electric
and an ideal magnetic mirror. For `T ≥ 0` and `d > 0`. For `T > 0` it is a hypothesis that the integral over `q` has a
limit for `ξ → 0⁺` at every distance, which defines the term `n = 0`. -/
theorem theorem_3_1 (B₁ B₂ : Body F L) (hT : 0 ≤ T) (hd : 0 < d) (hs : 0 < T → HasStaticLimit B₁ B₂) :
    spectralSum C F L T (mirrorEnergy d) ≤ freeEnergy C B₁ B₂ T d ∧
      freeEnergy C B₁ B₂ T d ≤ spectralSum C F L T (mixedEnergy d) := by
  sorry

/-- Theorem 3.1, the values: for `T ≥ 0` and `d > 0` two ideal mirrors of the same kind have the lower one, an
electric and a magnetic mirror the upper one. -/
theorem theorem_3_1_mirrors (F : Fluid) (L : Period) (hT : 0 ≤ T) (hd : 0 < d) :
    freeEnergy C (electricMirror F L) (electricMirror F L) T d = spectralSum C F L T (mirrorEnergy d) ∧
      freeEnergy C (magneticMirror F L) (magneticMirror F L) T d = spectralSum C F L T (mirrorEnergy d) ∧
      freeEnergy C (electricMirror F L) (magneticMirror F L) T d = spectralSum C F L T (mixedEnergy d) := by
  sorry

/-- **Theorem 3.2.** The free energy is differentiable with respect to the distance, and the attractive pressure is at
most that of two ideal mirrors. For `T ≥ 0` and `d > 0`. For `T > 0` it is a hypothesis that the integral over `q` has
a limit for `ξ → 0⁺` at every distance, which defines the term `n = 0`. -/
theorem theorem_3_2 (B₁ B₂ : Body F L) (hT : 0 ≤ T) (hd : 0 < d) (hs : 0 < T → HasStaticLimit B₁ B₂) :
    DifferentiableAt ℝ (freeEnergy C B₁ B₂ T) d ∧
      pressure C B₁ B₂ T d ≤ spectralSum C F L T (mirrorPressure d) := by
  sorry

/-- Theorem 3.2, the value: for `T ≥ 0` and `d > 0` the right side is the pressure between two ideal mirrors of the
same kind. -/
theorem theorem_3_2_mirrors (F : Fluid) (L : Period) (hT : 0 ≤ T) (hd : 0 < d) :
    pressure C (electricMirror F L) (electricMirror F L) T d = spectralSum C F L T (mirrorPressure d) ∧
      pressure C (magneticMirror F L) (magneticMirror F L) T d = spectralSum C F L T (mirrorPressure d) := by
  sorry

open Matrix in
open scoped ComplexOrder in
/-- **Proposition 3.3.** At given `ξ` and `q`, for finitely many waves with decay constants `κ_j > 0`, matrices `R₁`,
`R₂` that do not increase the norm, `P(x) = diag (e^{-κ_j x})` and `d > 0`: the derivative `f` of
`Re ln det (1 - P R₁ P R₂)` with respect to the distance at `d` equals the value `f₀` of ideal mirrors if and only if
`R₁` is unitary, `R₂ = R₁⁻¹`, and `R₁` commutes with `P(d)`. -/
theorem proposition_3_3 {n : Type*} [Fintype n] [DecidableEq n] {κ : n → ℝ} (hκ : ∀ j, 0 < κ j)
    {R₁ R₂ : Matrix n n ℂ} (h₁ : ∀ v, ‖toEuclideanLin R₁ v‖ ≤ ‖v‖) (h₂ : ∀ v, ‖toEuclideanLin R₂ v‖ ≤ ‖v‖)
    {P : ℝ → Matrix n n ℂ} (hP : P = fun x => diagonal fun j => (Real.exp (-(κ j * x)) : ℂ)) (hd : 0 < d) :
    deriv (fun x => Real.log ‖(1 - P x * R₁ * P x * R₂).det‖) d = ∑ j, mirrorPressure d (κ j) ↔
      R₁ ∈ unitaryGroup n ℂ ∧ R₂ = R₁⁻¹ ∧ R₁ * P d = P d * R₁ := by
  sorry

/-- **Theorem 3.4.** The repulsive pressure is at most that between an ideal electric and an ideal magnetic mirror at
the distance `d/2`. For `T ≥ 0` and `d > 0`. For `T > 0` it is a hypothesis that the integral over `q` has a limit for
`ξ → 0⁺` at every distance, which defines the term `n = 0`. -/
theorem theorem_3_4 (B₁ B₂ : Body F L) (hT : 0 ≤ T) (hd : 0 < d) (hs : 0 < T → HasStaticLimit B₁ B₂) :
    -pressure C B₁ B₂ T d ≤ spectralSum C F L T (mixedPressure (d / 2)) := by
  sorry

/-- Theorem 3.4, the value: the repulsive pressure between an electric and a magnetic mirror at the distance `d > 0`,
for `T ≥ 0`. -/
theorem theorem_3_4_mirrors (F : Fluid) (L : Period) (hT : 0 ≤ T) (hd : 0 < d) :
    -pressure C (electricMirror F L) (magneticMirror F L) T d = spectralSum C F L T (mixedPressure d) := by
  sorry

/-- Theorem 3.4 in the empty gap at `T = 0`, for `d > 0`: the limit is 14 times the pressure `π² ħ c / (240 d⁴)` of
Casimir. -/
theorem theorem_3_4_vacuum (L : Period) {ε₀ μ₀ : ℝ} (hε : 0 < ε₀) (hμ : 0 < μ₀) (hd : 0 < d) :
    spectralSum C (vacuum ε₀ μ₀ hε hμ) L 0 (mixedPressure (d / 2)) =
      14 * (Real.pi ^ 2 * C.hbar * lightSpeed ε₀ μ₀ / (240 * d ^ 4)) := by
  sorry

/-- **Proposition 3.5.** For two bodies that are uniform along the gap, so that waves with different `G` are not
connected, the repulsive pressure is at most that between an ideal electric and an ideal magnetic mirror at the same
distance. For `T ≥ 0` and `d > 0`. For `T > 0` it is a hypothesis that the integral over `q` has a limit for `ξ → 0⁺`
at every distance, which defines the term `n = 0`. -/
theorem proposition_3_5 (B₁ B₂ : Body F L) (h₁ : B₁.Uniform) (h₂ : B₂.Uniform) (hT : 0 ≤ T) (hd : 0 < d)
    (hs : 0 < T → HasStaticLimit B₁ B₂) :
    -pressure C B₁ B₂ T d ≤ spectralSum C F L T (mixedPressure d) := by
  sorry

/-- Proposition 3.5 in the empty gap at `T = 0`, for `d > 0`: the limit is 7/8 of Casimir's pressure. -/
theorem proposition_3_5_vacuum (L : Period) {ε₀ μ₀ : ℝ} (hε : 0 < ε₀) (hμ : 0 < μ₀) (hd : 0 < d) :
    spectralSum C (vacuum ε₀ μ₀ hε hμ) L 0 (mixedPressure d) =
      7 / 8 * (Real.pi ^ 2 * C.hbar * lightSpeed ε₀ μ₀ / (240 * d ^ 4)) := by
  sorry

/-- **Corollary 3.6.** If `ε μ ≥ ε₀ μ₀` at every imaginary frequency `iξ`, `ξ > 0`, all limits hold with the values of
the empty gap, the last one for two bodies that are uniform along the gap. For `T ≥ 0` and `d > 0`. For `T > 0` it is
a hypothesis that the integral over `q` has a limit for `ξ → 0⁺` at every distance, which defines the term `n = 0`. -/
theorem corollary_3_6 (B₁ B₂ : Body F L) {ε₀ μ₀ : ℝ} (hε : 0 < ε₀) (hμ : 0 < μ₀)
    (hF : ∀ ξ, 0 < ξ → ε₀ * μ₀ ≤ F.ε ξ * F.μ ξ) (hT : 0 ≤ T) (hd : 0 < d) (hs : 0 < T → HasStaticLimit B₁ B₂) :
    spectralSum C (vacuum ε₀ μ₀ hε hμ) L T (mirrorEnergy d) ≤ freeEnergy C B₁ B₂ T d ∧
      freeEnergy C B₁ B₂ T d ≤ spectralSum C (vacuum ε₀ μ₀ hε hμ) L T (mixedEnergy d) ∧
      pressure C B₁ B₂ T d ≤ spectralSum C (vacuum ε₀ μ₀ hε hμ) L T (mirrorPressure d) ∧
      -pressure C B₁ B₂ T d ≤ spectralSum C (vacuum ε₀ μ₀ hε hμ) L T (mixedPressure (d / 2)) ∧
      (B₁.Uniform → B₂.Uniform →
        -pressure C B₁ B₂ T d ≤ spectralSum C (vacuum ε₀ μ₀ hε hμ) L T (mixedPressure d)) := by
  sorry

/-- **Corollary 3.7** at `T = 0`, for the empty gap, passive bodies and `d > 0`. -/
theorem corollary_3_7 {ε₀ μ₀ : ℝ} {hε : 0 < ε₀} {hμ : 0 < μ₀} (B₁ B₂ : Body (vacuum ε₀ μ₀ hε hμ) L) (hd : 0 < d) :
    -(Real.pi ^ 2 * C.hbar * lightSpeed ε₀ μ₀ / (720 * d ^ 3)) ≤ freeEnergy C B₁ B₂ 0 d ∧
      freeEnergy C B₁ B₂ 0 d ≤ 7 / 8 * (Real.pi ^ 2 * C.hbar * lightSpeed ε₀ μ₀ / (720 * d ^ 3)) ∧
      -14 * (Real.pi ^ 2 * C.hbar * lightSpeed ε₀ μ₀ / (240 * d ^ 4)) ≤ pressure C B₁ B₂ 0 d ∧
      pressure C B₁ B₂ 0 d ≤ Real.pi ^ 2 * C.hbar * lightSpeed ε₀ μ₀ / (240 * d ^ 4) := by
  sorry

/-- Corollary 3.7, the number: at `d = 100 nm` the limit of the pressure is 13.0 Pa (SI units, `ħ = 1.054571817e-34`,
`c = 299792458`). -/
theorem corollary_3_7_number :
    |Real.pi ^ 2 * 1.054571817e-34 * 299792458 / (240 * (1e-7) ^ 4) - 13.0| < 0.05 := by
  sorry

/-- Corollary 3.7 at large distance, for the empty gap, `T > 0`, `d > 0`, and bodies with a limit `ξ → 0⁺` of the
integral over `q`, which defines the term `n = 0`: with `x = 4π k_B T d / (ħ c) ≥ 1` the limits for the attraction are
`ζ(3) k_B T / (8π d²)` and `ζ(3) k_B T / (4π d³)` up to terms that are at most `5 (1 + x) e^{-x} k_B T / (4π d²)` and
`13 (1 + x²) e^{-x} k_B T / (4π d³)`. Here `ζ(3) = ∑ 1/n³`. -/
theorem corollary_3_7_large_distance {ε₀ μ₀ : ℝ} {hε : 0 < ε₀} {hμ : 0 < μ₀} (B₁ B₂ : Body (vacuum ε₀ μ₀ hε hμ) L)
    (hT : 0 < T) (hd : 0 < d) (hs : HasStaticLimit B₁ B₂) {x : ℝ}
    (hx : x = 4 * Real.pi * C.kB * T * d / (C.hbar * lightSpeed ε₀ μ₀)) (hx1 : 1 ≤ x) :
    -freeEnergy C B₁ B₂ T d ≤ (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) * C.kB * T / (8 * Real.pi * d ^ 2) +
          C.kB * T / (4 * Real.pi * d ^ 2) * (5 * (1 + x) * Real.exp (-x)) ∧
      pressure C B₁ B₂ T d ≤ (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) * C.kB * T / (4 * Real.pi * d ^ 3) +
          C.kB * T / (4 * Real.pi * d ^ 3) * (13 * (1 + x ^ 2) * Real.exp (-x)) := by
  sorry

end Limits

/-! ### Section 4 -/

section Density
variable (C : Constants) (L : Period) {cell : Set Plane} {c μ₀ T d : ℝ} {I : Type*}

/-- **Theorem 4.1.** Body 1 lies in `z < 0` and body 2 in `z > d`, with `d > 0`, an empty gap, and `T ≥ 0`. `M₀` is an
operator with the properties in `FreeOperator`. (H4): the free energy is `responseEnergy`, for a function `Λ` of the
responses that changes by the published formula `ChangeFormula`. (H5): the responses `K₁`, `K₂` are bounded Hermitian
operators on the square integrable fields, at most the multiplication by the functions `ρ_i`, the sums `∑_s n_s q_s² /
m_s` over the charges, and `M₀ + μ₀ K_i` is bounded below by a positive number and has a bounded inverse. Let `K₂ ≥
0`. The functions `ρ_i ≥ 0` vanish outside the bodies. Then the free energy is not below that of two loss-free plasmas
with the densities `ρ₁` and `ρ₂`. It is not below that of two half-spaces `z < 0` and `z > d` filled with plasma of
the densities `m₁` and `m₂` either, for all upper bounds `m_i` of `ρ_i` in the bodies, for example the largest values,
if there are any. In each comparison the scattering formula converges for the responses that it names
(`ResponseConverges`, for `T > 0` with the limit `ξ → 0⁺`). -/
theorem theorem_4_1 (hT : 0 ≤ T) (hd : 0 < d) (hμ : 0 < μ₀) (M : FreeOperator L cell c) (b : HilbertBasis I ℂ (Field cell))
    (Λ : ℝ → Plane → (Field cell →L[ℂ] Field cell) → (Field cell →L[ℂ] Field cell) → ℝ)
    (hΛ : ∀ ξ, 0 < ξ → ∀ q, ChangeFormula M μ₀ ξ q d b (Λ ξ q))
    {K₁ K₂ : ℝ → Plane → Field cell →L[ℂ] Field cell} {D₁ D₂ : Field cell →L[ℂ] Field cell} {ρ₁ ρ₂ : Space → ℝ}
    (hK₁ : ∀ ξ, 0 < ξ → ∀ q, IsSelfAdjoint (K₁ ξ q) ∧ K₁ ξ q ≤ D₁ ∧
      M.Invertible μ₀ ξ q (K₁ ξ q) ∧ ActsIn (K₁ ξ q) below)
    (hK₂ : ∀ ξ, 0 < ξ → ∀ q, 0 ≤ K₂ ξ q ∧ K₂ ξ q ≤ D₂ ∧
      M.Invertible μ₀ ξ q (K₂ ξ q) ∧ ActsIn (K₂ ξ q) (above d))
    (hD₁ : IsMultiplication D₁ fun x => ρ₁ x • 1) (hD₂ : IsMultiplication D₂ fun x => ρ₂ x • 1)
    (hρ₁ : ∀ x, 0 ≤ ρ₁ x ∧ (x ∉ below → ρ₁ x = 0)) (hρ₂ : ∀ x, 0 ≤ ρ₂ x ∧ (x ∉ above d → ρ₂ x = 0))
    (hcK : ResponseConverges C L Λ K₁ K₂ T) :
    (ResponseConverges C L Λ (fun _ _ => D₁) (fun _ _ => D₂) T →
        responseEnergy C L Λ (fun _ _ => D₁) (fun _ _ => D₂) T ≤ responseEnergy C L Λ K₁ K₂ T) ∧
      ∀ (E₁ E₂ : Field cell →L[ℂ] Field cell) (m₁ m₂ : ℝ),
        (IsMultiplication E₁ fun x => (if x.2 < 0 then m₁ else 0) • 1) →
        (IsMultiplication E₂ fun x => (if d < x.2 then m₂ else 0) • 1) →
        (∀ x ∈ below, ρ₁ x ≤ m₁) → (∀ x ∈ above d, ρ₂ x ≤ m₂) →
        ResponseConverges C L Λ (fun _ _ => E₁) (fun _ _ => E₂) T →
        responseEnergy C L Λ (fun _ _ => E₁) (fun _ _ => E₂) T ≤ responseEnergy C L Λ K₁ K₂ T := by
  sorry

/-- **Theorem 4.1 for the scattering formula.** `B₁`, `B₂` are passive bodies with the responses `K₁`, `K₂` in the
sense of `Represents`: the logarithm in the scattering formula is the function `Λ` of the responses. The other
hypotheses are those of `theorem_4_1`: `T ≥ 0`, `d > 0`, an empty gap, `ChangeFormula`, (H5) with bounded operators,
`K₂ ≥ 0`, and densities `ρ_i ≥ 0` that vanish outside the bodies, body 1 in `z < 0`, body 2 in `z > d`. For `T > 0` it
is a hypothesis that all pairs of bodies have a limit `ξ → 0⁺` at every distance, which defines the term `n = 0`. Then
the free energy of the bodies is not below that of two loss-free plasmas `P₁`, `P₂`, passive bodies with the responses
`D₁`, `D₂` in the same sense, nor below that of two half-spaces `Q₁`, `Q₂` filled with plasma of densities `m₁`, `m₂`
that are upper bounds of `ρ₁`, `ρ₂`. -/
theorem theorem_4_1_scattering (hT : 0 ≤ T) (hd : 0 < d) {ε₀ : ℝ} {hε : 0 < ε₀} {hμ : 0 < μ₀}
    (M : FreeOperator L cell (lightSpeed ε₀ μ₀)) (b : HilbertBasis I ℂ (Field cell))
    (Λ : ℝ → Plane → (Field cell →L[ℂ] Field cell) → (Field cell →L[ℂ] Field cell) → ℝ)
    (hΛ : ∀ ξ, 0 < ξ → ∀ q, ChangeFormula M μ₀ ξ q d b (Λ ξ q))
    {K₁ K₂ : ℝ → Plane → Field cell →L[ℂ] Field cell} {D₁ D₂ : Field cell →L[ℂ] Field cell} {ρ₁ ρ₂ : Space → ℝ}
    (hK₁ : ∀ ξ, 0 < ξ → ∀ q, IsSelfAdjoint (K₁ ξ q) ∧ K₁ ξ q ≤ D₁ ∧
      M.Invertible μ₀ ξ q (K₁ ξ q) ∧ ActsIn (K₁ ξ q) below)
    (hK₂ : ∀ ξ, 0 < ξ → ∀ q, 0 ≤ K₂ ξ q ∧ K₂ ξ q ≤ D₂ ∧
      M.Invertible μ₀ ξ q (K₂ ξ q) ∧ ActsIn (K₂ ξ q) (above d))
    (hD₁ : IsMultiplication D₁ fun x => ρ₁ x • 1) (hD₂ : IsMultiplication D₂ fun x => ρ₂ x • 1)
    (hρ₁ : ∀ x, 0 ≤ ρ₁ x ∧ (x ∉ below → ρ₁ x = 0)) (hρ₂ : ∀ x, 0 ≤ ρ₂ x ∧ (x ∉ above d → ρ₂ x = 0))
    (B₁ B₂ : Body (vacuum ε₀ μ₀ hε hμ) L) (hB : Represents B₁ B₂ d Λ K₁ K₂)
    (hsB : 0 < T → HasStaticLimit B₁ B₂) :
    (∀ P₁ P₂ : Body (vacuum ε₀ μ₀ hε hμ) L, Represents P₁ P₂ d Λ (fun _ _ => D₁) (fun _ _ => D₂) →
        (0 < T → HasStaticLimit P₁ P₂) → freeEnergy C P₁ P₂ T d ≤ freeEnergy C B₁ B₂ T d) ∧
      ∀ (E₁ E₂ : Field cell →L[ℂ] Field cell) (m₁ m₂ : ℝ) (Q₁ Q₂ : Body (vacuum ε₀ μ₀ hε hμ) L),
        (IsMultiplication E₁ fun x => (if x.2 < 0 then m₁ else 0) • 1) →
        (IsMultiplication E₂ fun x => (if d < x.2 then m₂ else 0) • 1) →
        (∀ x ∈ below, ρ₁ x ≤ m₁) → (∀ x ∈ above d, ρ₂ x ≤ m₂) →
        Represents Q₁ Q₂ d Λ (fun _ _ => E₁) (fun _ _ => E₂) →
        (0 < T → HasStaticLimit Q₁ Q₂) → freeEnergy C Q₁ Q₂ T d ≤ freeEnergy C B₁ B₂ T d := by
  sorry

/-- **Corollary 4.2.** Two local bodies in `z < 0` and `z > d` that are not magnetic, with `d > 0`, an empty gap, and
`T ≥ 0`: `μ₀ K_i` is the multiplication by `(ε_i - 1) ξ²/c²`, a bounded operator, with real symmetric tensors `ε_i ≥
1` that are 1 outside the bodies. `M₀` is an operator with the properties in `FreeOperator`. The free energy is
`responseEnergy`, for a function `Λ` of the responses that changes by the published formula `ChangeFormula`. If `ε_i ≤
ε_i'` at every point and the scattering formula converges for both pairs (`ResponseConverges`, for `T > 0` with the
limit `ξ → 0⁺`), the free energy of the bodies with `ε_i'` is not higher. A body with a textured surface and the flat
body in which the texture is filled are the case that `ε_i'` belongs to the filled body. -/
theorem corollary_4_2 (hT : 0 ≤ T) (hd : 0 < d) (hμ : 0 < μ₀) (M : FreeOperator L cell c)
    (b : HilbertBasis I ℂ (Field cell))
    (Λ : ℝ → Plane → (Field cell →L[ℂ] Field cell) → (Field cell →L[ℂ] Field cell) → ℝ)
    (hΛ : ∀ ξ, 0 < ξ → ∀ q, ChangeFormula M μ₀ ξ q d b (Λ ξ q))
    {ε₁ ε₂ ε₁' ε₂' : ℝ → Space → Matrix (Fin 3) (Fin 3) ℝ} {K₁ K₂ K₁' K₂' : ℝ → Plane → Field cell →L[ℂ] Field cell}
    (hK₁ : ∀ ξ, 0 < ξ → ∀ q, IsMultiplication (K₁ ξ q) fun x => (ξ ^ 2 / (μ₀ * c ^ 2)) • (ε₁ ξ x - 1))
    (hK₂ : ∀ ξ, 0 < ξ → ∀ q, IsMultiplication (K₂ ξ q) fun x => (ξ ^ 2 / (μ₀ * c ^ 2)) • (ε₂ ξ x - 1))
    (hK₁' : ∀ ξ, 0 < ξ → ∀ q, IsMultiplication (K₁' ξ q) fun x => (ξ ^ 2 / (μ₀ * c ^ 2)) • (ε₁' ξ x - 1))
    (hK₂' : ∀ ξ, 0 < ξ → ∀ q, IsMultiplication (K₂' ξ q) fun x => (ξ ^ 2 / (μ₀ * c ^ 2)) • (ε₂' ξ x - 1))
    (h₁ : ∀ ξ, 0 < ξ → ∀ x, (ε₁ ξ x - 1).PosSemidef ∧ (ε₁' ξ x - ε₁ ξ x).PosSemidef)
    (h₂ : ∀ ξ, 0 < ξ → ∀ x, (ε₂ ξ x - 1).PosSemidef ∧ (ε₂' ξ x - ε₂ ξ x).PosSemidef)
    (hs₁ : ∀ ξ, 0 < ξ → ∀ x, x ∉ below → ε₁ ξ x = 1 ∧ ε₁' ξ x = 1)
    (hs₂ : ∀ ξ, 0 < ξ → ∀ x, x ∉ above d → ε₂ ξ x = 1 ∧ ε₂' ξ x = 1)
    (hcK : ResponseConverges C L Λ K₁ K₂ T) (hcK' : ResponseConverges C L Λ K₁' K₂' T) :
    responseEnergy C L Λ K₁' K₂' T ≤ responseEnergy C L Λ K₁ K₂ T := by
  sorry

/-- **Corollary 4.2 for the scattering formula.** `B₁`, `B₂` and `B₁'`, `B₂'` are passive bodies with the responses
`K₁`, `K₂` and `K₁'`, `K₂'` in the sense of `Represents`: the logarithm in the scattering formula is the function `Λ`
of the responses. The other hypotheses are those of `corollary_4_2`: `T ≥ 0`, `d > 0`, an empty gap, `ChangeFormula`,
and bounded, real symmetric permittivity tensors `1 ≤ ε_i ≤ ε_i'` that are 1 outside the bodies. For `T > 0` it is a
hypothesis that both pairs have a limit `ξ → 0⁺` at every distance, which defines the term `n = 0`. Then the free
energy of the bodies with `ε_i'` is not higher. -/
theorem corollary_4_2_scattering (hT : 0 ≤ T) (hd : 0 < d) {ε₀ : ℝ} {hε : 0 < ε₀} {hμ : 0 < μ₀}
    (M : FreeOperator L cell (lightSpeed ε₀ μ₀))
    (b : HilbertBasis I ℂ (Field cell))
    (Λ : ℝ → Plane → (Field cell →L[ℂ] Field cell) → (Field cell →L[ℂ] Field cell) → ℝ)
    (hΛ : ∀ ξ, 0 < ξ → ∀ q, ChangeFormula M μ₀ ξ q d b (Λ ξ q))
    {ε₁ ε₂ ε₁' ε₂' : ℝ → Space → Matrix (Fin 3) (Fin 3) ℝ} {K₁ K₂ K₁' K₂' : ℝ → Plane → Field cell →L[ℂ] Field cell}
    (hK₁ : ∀ ξ, 0 < ξ → ∀ q, IsMultiplication (K₁ ξ q) fun x => (ξ ^ 2 / (μ₀ * lightSpeed ε₀ μ₀ ^ 2)) • (ε₁ ξ x - 1))
    (hK₂ : ∀ ξ, 0 < ξ → ∀ q, IsMultiplication (K₂ ξ q) fun x => (ξ ^ 2 / (μ₀ * lightSpeed ε₀ μ₀ ^ 2)) • (ε₂ ξ x - 1))
    (hK₁' : ∀ ξ, 0 < ξ → ∀ q, IsMultiplication (K₁' ξ q) fun x => (ξ ^ 2 / (μ₀ * lightSpeed ε₀ μ₀ ^ 2)) • (ε₁' ξ x - 1))
    (hK₂' : ∀ ξ, 0 < ξ → ∀ q, IsMultiplication (K₂' ξ q) fun x => (ξ ^ 2 / (μ₀ * lightSpeed ε₀ μ₀ ^ 2)) • (ε₂' ξ x - 1))
    (h₁ : ∀ ξ, 0 < ξ → ∀ x, (ε₁ ξ x - 1).PosSemidef ∧ (ε₁' ξ x - ε₁ ξ x).PosSemidef)
    (h₂ : ∀ ξ, 0 < ξ → ∀ x, (ε₂ ξ x - 1).PosSemidef ∧ (ε₂' ξ x - ε₂ ξ x).PosSemidef)
    (hs₁ : ∀ ξ, 0 < ξ → ∀ x, x ∉ below → ε₁ ξ x = 1 ∧ ε₁' ξ x = 1)
    (hs₂ : ∀ ξ, 0 < ξ → ∀ x, x ∉ above d → ε₂ ξ x = 1 ∧ ε₂' ξ x = 1)
    (B₁ B₂ B₁' B₂' : Body (vacuum ε₀ μ₀ hε hμ) L) (hB : Represents B₁ B₂ d Λ K₁ K₂)
    (hB' : Represents B₁' B₂' d Λ K₁' K₂') (hsB : 0 < T → HasStaticLimit B₁ B₂)
    (hsB' : 0 < T → HasStaticLimit B₁' B₂') : freeEnergy C B₁' B₂' T d ≤ freeEnergy C B₁ B₂ T d := by
  sorry

end Density

end CasimirCeiling
