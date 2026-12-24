-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Van der Waals and Casimir forces between passive bodies: the objects

All definitions that the theorems in `Paper/Main.lean` use. Body 1 lies below the flat gap `0 < z < d`, body 2 above it.
Frequencies are imaginary, `ω = iξ`. Both bodies are periodic along the gap with a common lattice.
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

end CasimirCeiling
