-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CasimirCeiling.Proofs.DensityStep
public import CasimirCeiling.Proofs.Poynting

/-!
# How strongly can neutral bodies attract?

The numbered results of the paper, in its order. The hypotheses (H1) to (H4) are the definitions of `Fluid`, `Period`,
`Body` and `freeEnergy` in `Defs/Main.lean`, and (H5) stands in the hypotheses of Theorem 4.1.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ComplexConjugate InnerProductSpace

namespace CasimirCeiling

/-! ### Sections 2 and 3 -/

section Limits
variable (C : Constants) {F : Fluid} {L : Period} {T d : ℝ}

/-- **Lemma 2.1.** At every `ξ > 0` and every Bloch vector the reflection operator of a body that supplies no energy
is a contraction. That the body supplies no energy is the field `passive` of `Body`, on the plane that bounds the gap.
`lemma_2_1_maxwell` is the bound for one solution of Maxwell's equations. -/
theorem lemma_2_1 (B : Body F L) {ξ : ℝ} (hξ : 0 < ξ) (q : Plane) (a : Amp L.Wave) : ‖B.refl ξ q a‖ ≤ ‖a‖ :=
  norm_refl_le B hξ q a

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
  refine norm_le_of_flux hu hY he hh ?_
  have h1 : ⟪e, h⟫_ℂ = ∫ x in S, ⟪tangentialE E x, tangentialH H x⟫_ℂ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hE, hH] with x h2 h3
    rw [h2, h3]
  rw [h1, poynting hS hb hM]
  exact mul_nonneg hξ.le hP

/-- The sums and integrals in the scattering formula converge for passive bodies at every distance `d > 0`: the
integral over the Brillouin zone at every `ξ > 0`, the sum over `n ≥ 1` for `T > 0`, and the integral over `ξ > 0` for
`T = 0`. -/
theorem scattering_formula_converges (B₁ B₂ : Body F L) (hd : 0 < d) :
    (∀ ξ, 0 < ξ → IntegrableOn (fun q => logDet (L.decay F ξ q) (B₁.refl ξ q) (B₂.refl ξ q) d) L.zone) ∧
      (0 < T → Summable fun n : ℕ => zoneLogDet B₁ B₂ d (C.freq T (n + 1))) ∧
      IntegrableOn (zoneLogDet B₁ B₂ d) (Ioi 0) :=
  scattering_converges C B₁ B₂ hd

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
      fredholmDet (roundTrip (fun j => Real.exp (-(L.decay F ξ q j * d))) (B₁.refl ξ q) (B₂.refl ξ q)) ≠ 0 :=
  det_converges B₁ B₂ hξ hd

/-- The values of ideal mirrors exist: for `d > 0` and each of the four functions `g` of the decay constant the sum
over the waves converges for almost every `q`, the integral over `q` at every `ξ ≥ 0`, the sum over `n ≥ 1` for
`T > 0`, and the integral over `ξ > 0` for `T = 0`. -/
theorem ideal_values_converge (F : Fluid) (L : Period) (hd : 0 < d) {g : ℝ → ℝ}
    (hg : g = mirrorEnergy d ∨ g = mixedEnergy d ∨ g = mirrorPressure d ∨ g = mixedPressure d) :
    (∀ ξ, 0 ≤ ξ → (∀ᵐ q ∂volume.restrict L.zone, Summable fun j => g (L.decay F ξ q j)) ∧
        IntegrableOn (fun q => ∑' j, g (L.decay F ξ q j)) L.zone) ∧
      (0 < T → Summable fun n : ℕ => L.mean fun q => ∑' j, g (L.decay F (C.freq T (n + 1)) q j)) ∧
      IntegrableOn (fun ξ => L.mean fun q => ∑' j, g (L.decay F ξ q j)) (Ioi 0) := by
  refine spectral_converges C F L ?_
  rcases hg with h | h | h | h <;> rw [h]
  exacts [decays_mirrorEnergy hd, decays_mixedEnergy hd, decays_mirrorPressure hd, decays_mixedPressure hd]

/-- **Theorem 3.1.** The interaction free energy lies between that of two ideal mirrors and that of an ideal electric
and an ideal magnetic mirror. For `T ≥ 0` and `d > 0`. For `T > 0` it is a hypothesis that the integral over `q` has a
limit for `ξ → 0⁺` at every distance, which defines the term `n = 0`. -/
theorem theorem_3_1 (B₁ B₂ : Body F L) (hT : 0 ≤ T) (hd : 0 < d) (hs : 0 < T → HasStaticLimit B₁ B₂) :
    spectralSum C F L T (mirrorEnergy d) ≤ freeEnergy C B₁ B₂ T d ∧
      freeEnergy C B₁ B₂ T d ≤ spectralSum C F L T (mixedEnergy d) := by
  have hE := (waveFamily C B₁ B₂ hT).energy hd
  rw [spectralSum_eq C F L (decays_mirrorEnergy hd) hT, spectralSum_eq C F L (decays_mixedEnergy hd) hT,
    freeEnergy_eq C B₁ B₂ hT hd]
  rcases hT.eq_or_lt with h | h
  · simp only [ite_eq_left h.symm, zero_add]
    exact hE
  · have hS := static_energy (hs h) hd
    have hk : 0 < C.kB * T := mul_pos C.kB_pos h
    simp only [ite_eq_right h.ne']
    exact ⟨add_le_add (mul_le_mul_of_nonneg_left (by linarith) hk.le) hE.1,
      add_le_add (mul_le_mul_of_nonneg_left (by linarith) hk.le) hE.2⟩

/-- Theorem 3.1, the values: for `T ≥ 0` and `d > 0` two ideal mirrors of the same kind have the lower one, an
electric and a magnetic mirror the upper one. -/
theorem theorem_3_1_mirrors (F : Fluid) (L : Period) (hT : 0 ≤ T) (hd : 0 < d) :
    freeEnergy C (electricMirror F L) (electricMirror F L) T d = spectralSum C F L T (mirrorEnergy d) ∧
      freeEnergy C (magneticMirror F L) (magneticMirror F L) T d = spectralSum C F L T (mirrorEnergy d) ∧
      freeEnergy C (electricMirror F L) (magneticMirror F L) T d = spectralSum C F L T (mixedEnergy d) := by
  rw [freeEnergy_magnetic]
  have hpos := (waveFamily C (electricMirror F L) (electricMirror F L) hT).pos
  have hsum := (waveFamily C (electricMirror F L) (electricMirror F L) hT).summable
  have hE : freeEnergy C (electricMirror F L) (electricMirror F L) T d = spectralSum C F L T (mirrorEnergy d) := by
    rw [spectralSum_eq C F L (decays_mirrorEnergy hd) hT, freeEnergy_eq C _ _ hT hd, staticLogDet_electric F L hd]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hpos, hsum] with x h1 h2
    exact logDet_electric h1 h2 hd
  refine ⟨hE, hE, ?_⟩
  · rw [spectralSum_eq C F L (decays_mixedEnergy hd) hT, freeEnergy_eq C _ _ hT hd, staticLogDet_mixed F L hd]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hpos, hsum] with x h1 h2
    exact logDet_mixed h1 h2 hd

/-- **Theorem 3.2.** The free energy is differentiable with respect to the distance, and the attractive pressure is at
most that of two ideal mirrors. For `T ≥ 0` and `d > 0`. For `T > 0` it is a hypothesis that the integral over `q` has
a limit for `ξ → 0⁺` at every distance, which defines the term `n = 0`. -/
theorem theorem_3_2 (B₁ B₂ : Body F L) (hT : 0 ≤ T) (hd : 0 < d) (hs : 0 < T → HasStaticLimit B₁ B₂) :
    DifferentiableAt ℝ (freeEnergy C B₁ B₂ T) d ∧
      pressure C B₁ B₂ T d ≤ spectralSum C F L T (mirrorPressure d) :=
  ⟨(pressure_bounds C B₁ B₂ hT hd hs).1, (pressure_bounds C B₁ B₂ hT hd hs).2.1⟩

/-- Theorem 3.2, the value: for `T ≥ 0` and `d > 0` the right side is the pressure between two ideal mirrors of the
same kind. -/
theorem theorem_3_2_mirrors (F : Fluid) (L : Period) (hT : 0 ≤ T) (hd : 0 < d) :
    pressure C (electricMirror F L) (electricMirror F L) T d = spectralSum C F L T (mirrorPressure d) ∧
      pressure C (magneticMirror F L) (magneticMirror F L) T d = spectralSum C F L T (mirrorPressure d) := by
  rw [pressure, pressure, freeEnergy_magnetic]
  refine and_self_iff.2 ?_
  have hpos := (waveFamily C (electricMirror F L) (electricMirror F L) hT).pos
  have hsum := (waveFamily C (electricMirror F L) (electricMirror F L) hT).summable
  rw [(hasDerivAt_freeEnergy C _ _ hT hd fun _ => hasDerivAt_static_electric F L hd).deriv,
    spectralSum_eq C F L (decays_mirrorPressure hd) hT]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hpos, hsum] with x h1 h2
  exact deriv_logDet_electric h1 h2 hd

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
  have hc : ∀ {R : Matrix n n ℂ}, (∀ v, ‖toEuclideanLin R v‖ ≤ ‖v‖) → (1 - R * Rᴴ).PosSemidef :=
    posSemidef_of_norm_le
  have hf : (fun x => Real.log ‖(1 - P x * R₁ * P x * R₂).det‖) = finiteLogDet κ R₁ R₂ := by
    funext x
    simp only [finiteLogDet, hP, Matrix.mul_assoc]
  have hv : ∑ j, mirrorPressure d (κ j) = ∑ j, 2 * κ j / (Real.exp (2 * κ j * d) - 1) := rfl
  obtain ⟨f, hD, -, -⟩ := finite_pressure hκ (hc h₁) (hc h₂) hd
  have hiff := finite_equality hκ (hc h₁) (hc h₂) hd
  rw [hf, hv]
  have hP' : P d = diagonal fun j => (Real.exp (-(κ j * d)) : ℂ) := by rw [hP]
  rw [hP', ← hiff]
  exact ⟨fun h => h ▸ hD.differentiableAt.hasDerivAt, fun h => h.deriv⟩

/-- **Theorem 3.4.** The repulsive pressure is at most that between an ideal electric and an ideal magnetic mirror at
the distance `d/2`. For `T ≥ 0` and `d > 0`. For `T > 0` it is a hypothesis that the integral over `q` has a limit for
`ξ → 0⁺` at every distance, which defines the term `n = 0`. -/
theorem theorem_3_4 (B₁ B₂ : Body F L) (hT : 0 ≤ T) (hd : 0 < d) (hs : 0 < T → HasStaticLimit B₁ B₂) :
    -pressure C B₁ B₂ T d ≤ spectralSum C F L T (mixedPressure (d / 2)) :=
  (pressure_bounds C B₁ B₂ hT hd hs).2.2.1

/-- Theorem 3.4, the value: the repulsive pressure between an electric and a magnetic mirror at the distance `d > 0`,
for `T ≥ 0`. -/
theorem theorem_3_4_mirrors (F : Fluid) (L : Period) (hT : 0 ≤ T) (hd : 0 < d) :
    -pressure C (electricMirror F L) (magneticMirror F L) T d = spectralSum C F L T (mixedPressure d) := by
  have hpos := (waveFamily C (electricMirror F L) (magneticMirror F L) hT).pos
  have hsum := (waveFamily C (electricMirror F L) (magneticMirror F L) hT).summable
  have hI : ∫ x : ℝ × Plane, deriv (logDet (L.decay F x.1 x.2) ((electricMirror F L).refl x.1 x.2)
      ((magneticMirror F L).refl x.1 x.2)) d ∂(C.freqMeasure T).prod L.zoneMeasure =
      -∫ x : ℝ × Plane, ∑' j, mixedPressure d (L.decay F x.1 x.2 j) ∂(C.freqMeasure T).prod L.zoneMeasure := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hpos, hsum] with x h1 h2
    exact deriv_logDet_mixed h1 h2 hd
  rw [pressure, (hasDerivAt_freeEnergy C _ _ hT hd fun _ => hasDerivAt_static_mixed F L hd).deriv,
    spectralSum_eq C F L (decays_mixedPressure hd) hT, hI]
  split_ifs <;> ring

/-- Theorem 3.4 in the empty gap at `T = 0`, for `d > 0`: the limit is 14 times the pressure `π² ħ c / (240 d⁴)` of
Casimir. -/
theorem theorem_3_4_vacuum (L : Period) {ε₀ μ₀ : ℝ} (hε : 0 < ε₀) (hμ : 0 < μ₀) (hd : 0 < d) :
    spectralSum C (vacuum ε₀ μ₀ hε hμ) L 0 (mixedPressure (d / 2)) =
      14 * (Real.pi ^ 2 * C.hbar * lightSpeed ε₀ μ₀ / (240 * d ^ 4)) := by
  rw [spectralSum_zero_vacuum C L hε hμ (decays_mixedPressure (half_pos hd)), integral_mixedPressure (half_pos hd)]
  have := Real.pi_pos
  field_simp
  ring

/-- **Proposition 3.5.** For two bodies that are uniform along the gap, so that waves with different `G` are not
connected, the repulsive pressure is at most that between an ideal electric and an ideal magnetic mirror at the same
distance. For `T ≥ 0` and `d > 0`. For `T > 0` it is a hypothesis that the integral over `q` has a limit for `ξ → 0⁺`
at every distance, which defines the term `n = 0`. -/
theorem proposition_3_5 (B₁ B₂ : Body F L) (h₁ : B₁.Uniform) (h₂ : B₂.Uniform) (hT : 0 ≤ T) (hd : 0 < d)
    (hs : 0 < T → HasStaticLimit B₁ B₂) :
    -pressure C B₁ B₂ T d ≤ spectralSum C F L T (mixedPressure d) :=
  (pressure_bounds C B₁ B₂ hT hd hs).2.2.2 h₁ h₂

/-- Proposition 3.5 in the empty gap at `T = 0`, for `d > 0`: the limit is 7/8 of Casimir's pressure. -/
theorem proposition_3_5_vacuum (L : Period) {ε₀ μ₀ : ℝ} (hε : 0 < ε₀) (hμ : 0 < μ₀) (hd : 0 < d) :
    spectralSum C (vacuum ε₀ μ₀ hε hμ) L 0 (mixedPressure d) =
      7 / 8 * (Real.pi ^ 2 * C.hbar * lightSpeed ε₀ μ₀ / (240 * d ^ 4)) := by
  rw [spectralSum_zero_vacuum C L hε hμ (decays_mixedPressure hd), integral_mixedPressure hd]
  have := Real.pi_pos
  field_simp
  ring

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
  have h1 := theorem_3_1 C B₁ B₂ hT hd hs
  have h2 := pressure_bounds C B₁ B₂ hT hd hs
  have hneg : Decays fun κ => -mirrorEnergy d κ := by
    obtain ⟨hm, K, x, hx, hK⟩ := decays_mirrorEnergy hd
    exact ⟨hm.neg, K, x, hx, fun κ hκ => by simpa using hK κ hκ⟩
  have hv : ∀ G : Fluid, spectralSum C G L T (fun κ => -mirrorEnergy d κ) = -spectralSum C G L T (mirrorEnergy d) := by
    intro G
    rw [spectralSum_eq C G L hneg hT, spectralSum_eq C G L (decays_mirrorEnergy hd) hT]
    simp only [tsum_neg, Period.mean, integral_neg]
    split_ifs <;> ring
  have e := spectralSum_le_vacuum C F L hε hμ hF hT hneg fun κ hκ => by
    have := (mirrorEnergy_bounds hd hκ).1
    have := Real.exp_pos (-(2 * κ * d))
    linarith
  rw [hv, hv] at e
  have m := fun (x : ℝ) (hx : 0 < x) => spectralSum_le_vacuum C F L hε hμ hF hT (decays_mixedPressure hx) fun κ hκ =>
    (mixedPressure_bounds hx hκ).1
  exact ⟨by linarith [h1.1], h1.2.trans (spectralSum_le_vacuum C F L hε hμ hF hT (decays_mixedEnergy hd) fun κ hκ =>
      (mixedEnergy_bounds hd hκ).1),
    h2.2.1.trans (spectralSum_le_vacuum C F L hε hμ hF hT (decays_mirrorPressure hd) fun κ hκ =>
      (mirrorPressure_bounds hd hκ).1),
    h2.2.2.1.trans (m _ (half_pos hd)), fun u₁ u₂ => (h2.2.2.2 u₁ u₂).trans (m _ hd)⟩

/-- **Corollary 3.7** at `T = 0`, for the empty gap, passive bodies and `d > 0`. -/
theorem corollary_3_7 {ε₀ μ₀ : ℝ} {hε : 0 < ε₀} {hμ : 0 < μ₀} (B₁ B₂ : Body (vacuum ε₀ μ₀ hε hμ) L) (hd : 0 < d) :
    -(Real.pi ^ 2 * C.hbar * lightSpeed ε₀ μ₀ / (720 * d ^ 3)) ≤ freeEnergy C B₁ B₂ 0 d ∧
      freeEnergy C B₁ B₂ 0 d ≤ 7 / 8 * (Real.pi ^ 2 * C.hbar * lightSpeed ε₀ μ₀ / (720 * d ^ 3)) ∧
      -14 * (Real.pi ^ 2 * C.hbar * lightSpeed ε₀ μ₀ / (240 * d ^ 4)) ≤ pressure C B₁ B₂ 0 d ∧
      pressure C B₁ B₂ 0 d ≤ Real.pi ^ 2 * C.hbar * lightSpeed ε₀ μ₀ / (240 * d ^ 4) := by
  have h0 : (0 : ℝ) < 0 → HasStaticLimit B₁ B₂ := fun h => absurd h (lt_irrefl _)
  have h1 := theorem_3_1 C B₁ B₂ le_rfl hd h0
  have h2 := (theorem_3_2 C B₁ B₂ le_rfl hd h0).2
  have h3 := theorem_3_4 C B₁ B₂ le_rfl hd h0
  rw [theorem_3_4_vacuum C L hε hμ hd] at h3
  rw [spectralSum_zero_vacuum C L hε hμ (decays_mirrorEnergy hd), integral_mirrorEnergy hd,
    spectralSum_zero_vacuum C L hε hμ (decays_mixedEnergy hd), integral_mixedEnergy hd] at h1
  rw [spectralSum_zero_vacuum C L hε hμ (decays_mirrorPressure hd), integral_mirrorPressure hd] at h2
  have := Real.pi_pos
  refine ⟨le_trans (le_of_eq ?_) h1.1, h1.2.trans (le_of_eq ?_), by linarith, h2.trans (le_of_eq ?_)⟩ <;>
    (field_simp; try ring)

/-- Corollary 3.7, the number: at `d = 100 nm` the limit of the pressure is 13.0 Pa (SI units, `ħ = 1.054571817e-34`,
`c = 299792458`). -/
theorem corollary_3_7_number :
    |Real.pi ^ 2 * 1.054571817e-34 * 299792458 / (240 * (1e-7) ^ 4) - 13.0| < 0.05 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  rw [abs_lt]
  constructor <;> norm_num <;> nlinarith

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
  have h1 := theorem_3_1 C B₁ B₂ hT.le hd fun _ => hs
  have h2 := (theorem_3_2 C B₁ B₂ hT.le hd fun _ => hs).2
  have h3 := spectralSum_high_temperature C L hε hμ hT hd hx hx1
  exact ⟨by linarith [h1.1, h3.1], h2.trans h3.2⟩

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
  have p₁ := hD₁.nonneg fun x => (hρ₁ x).1
  have s₁ : ActsIn D₁ below := hD₁.actsIn fun x hx => by simp [(hρ₁ x).2 hx]
  have s₂ : ActsIn D₂ (above d) := hD₂.actsIn fun x hx => by simp [(hρ₂ x).2 hx]
  refine ⟨fun hcD => responseEnergy_mono C L hT hcK hcD fun ξ hξ q =>
      density_step L hd hμ (hΛ ξ hξ q) (hK₁ ξ hξ q) (hK₂ ξ hξ q) p₁ s₁ s₂, fun E₁ E₂ m₁ m₂ hE₁ hE₂ hm₁ hm₂ hcE => ?_⟩
  have t₁ : ActsIn E₁ below := hE₁.actsIn fun x hx => by
    have h : ¬x.2 < 0 := hx
    simp [h]
  have t₂ : ActsIn E₂ (above d) := hE₂.actsIn fun x hx => by
    have h : ¬d < x.2 := hx
    simp [h]
  have r₁ : ∀ x : Space, ρ₁ x ≤ if x.2 < 0 then m₁ else 0 := fun x => by
    split_ifs with h
    · exact hm₁ x h
    · exact ((hρ₁ x).2 h).le
  have r₂ : ∀ x : Space, ρ₂ x ≤ if d < x.2 then m₂ else 0 := fun x => by
    split_ifs with h
    · exact hm₂ x h
    · exact ((hρ₂ x).2 h).le
  have q₁ : D₁ ≤ E₁ := multiplication_mono hD₁ hE₁ (Eventually.of_forall fun x => by
    rw [← sub_smul]
    exact Matrix.PosSemidef.one.smul (sub_nonneg.2 (r₁ x)))
  have q₂ : D₂ ≤ E₂ := multiplication_mono hD₂ hE₂ (Eventually.of_forall fun x => by
    rw [← sub_smul]
    exact Matrix.PosSemidef.one.smul (sub_nonneg.2 (r₂ x)))
  exact responseEnergy_mono C L hT hcK hcE fun ξ hξ q =>
    density_step L hd hμ (hΛ ξ hξ q) ⟨(hK₁ ξ hξ q).1, (hK₁ ξ hξ q).2.1.trans q₁, (hK₁ ξ hξ q).2.2⟩
      ⟨(hK₂ ξ hξ q).1, (hK₂ ξ hξ q).2.1.trans q₂, (hK₂ ξ hξ q).2.2⟩ (p₁.trans q₁) t₁ t₂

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
  have h := theorem_4_1 C L hT hd hμ M b Λ hΛ hK₁ hK₂ hD₁ hD₂ hρ₁ hρ₂ (responseConverges C L hT hd hB hsB)
  refine ⟨fun P₁ P₂ hP hsP => ?_, fun E₁ E₂ m₁ m₂ Q₁ Q₂ hE₁ hE₂ hm₁ hm₂ hQ hsQ => ?_⟩
  · rw [freeEnergy_eq_responseEnergy C L hT hB, freeEnergy_eq_responseEnergy C L hT hP]
    exact h.1 (responseConverges C L hT hd hP hsP)
  · rw [freeEnergy_eq_responseEnergy C L hT hB, freeEnergy_eq_responseEnergy C L hT hQ]
    exact h.2 E₁ E₂ m₁ m₂ hE₁ hE₂ hm₁ hm₂ (responseConverges C L hT hd hQ hsQ)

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
  refine responseEnergy_mono C L hT hcK hcK' fun ξ hξ q => ?_
  have hc := M.speed_pos
  have hf : 0 ≤ ξ ^ 2 / (μ₀ * c ^ 2) := by positivity
  have hz : IsMultiplication (0 : Field cell →L[ℂ] Field cell) fun _ => 0 := fun u => by
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℂ (Fin 3)) 2 ((volume.restrict cell).prod (volume : Measure ℝ))]
      with x hx
    simpa using hx
  have p₁ : 0 ≤ K₁ ξ q := multiplication_mono hz (hK₁ ξ hξ q) (Eventually.of_forall fun x => by
    simpa using (h₁ ξ hξ x).1.smul hf)
  have p₂ : 0 ≤ K₂ ξ q := multiplication_mono hz (hK₂ ξ hξ q) (Eventually.of_forall fun x => by
    simpa using (h₂ ξ hξ x).1.smul hf)
  have q₁ : K₁ ξ q ≤ K₁' ξ q := multiplication_mono (hK₁ ξ hξ q) (hK₁' ξ hξ q) (Eventually.of_forall fun x => by
    rw [← smul_sub, sub_sub_sub_cancel_right]
    exact (h₁ ξ hξ x).2.smul hf)
  have q₂ : K₂ ξ q ≤ K₂' ξ q := multiplication_mono (hK₂ ξ hξ q) (hK₂' ξ hξ q) (Eventually.of_forall fun x => by
    rw [← smul_sub, sub_sub_sub_cancel_right]
    exact (h₂ ξ hξ x).2.smul hf)
  have i0 : M.Invertible μ₀ ξ q 0 := ⟨(ξ / c) ^ 2, by positivity, fun u => by simpa using M.lower ξ q u, fun f => by
    obtain ⟨u, hu⟩ := M.onto ξ hξ q f
    exact ⟨u, by simpa using hu⟩⟩
  have i₁ : M.Invertible μ₀ ξ q (K₁ ξ q) := by simpa using invertible_add hμ i0 p₁
  have i₂ : M.Invertible μ₀ ξ q (K₂ ξ q) := by simpa using invertible_add hμ i0 p₂
  have a₁ := (hK₁ ξ hξ q).actsIn (S := below) fun x hx => by simp [(hs₁ ξ hξ x hx).1]
  have a₂ := (hK₂ ξ hξ q).actsIn (S := above d) fun x hx => by simp [(hs₂ ξ hξ x hx).1]
  have a₁' := (hK₁' ξ hξ q).actsIn (S := below) fun x hx => by simp [(hs₁ ξ hξ x hx).2]
  have a₂' := (hK₂' ξ hξ q).actsIn (S := above d) fun x hx => by simp [(hs₂ ξ hξ x hx).2]
  exact density_step L hd hμ (hΛ ξ hξ q) ⟨IsSelfAdjoint.of_nonneg p₁, q₁, i₁, a₁⟩ ⟨p₂, q₂, i₂, a₂⟩ (p₁.trans q₁) a₁' a₂'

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
  rw [freeEnergy_eq_responseEnergy C L hT hB, freeEnergy_eq_responseEnergy C L hT hB']
  exact corollary_4_2 C L hT hd hμ M b Λ hΛ hK₁ hK₂ hK₁' hK₂' h₁ h₂ hs₁ hs₂
    (responseConverges C L hT hd hB hsB) (responseConverges C L hT hd hB' hsB')

end Density

end CasimirCeiling
