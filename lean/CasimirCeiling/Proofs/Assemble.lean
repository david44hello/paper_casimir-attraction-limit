-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CasimirCeiling.Proofs.Mirrors
public import CasimirCeiling.Proofs.Numbers
public import CasimirCeiling.Proofs.Equality

/-!
# The free energy and its derivative

The parts at `ξ > 0` and the term `n = 0` together.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set

namespace CasimirCeiling

open Matrix in
open scoped ComplexOrder in
/-- A matrix that does not increase the norm of any vector is a contraction in the Loewner order. -/
theorem posSemidef_of_norm_le {n : Type*} [Fintype n] [DecidableEq n] {R : Matrix n n ℂ}
    (h : ∀ v, ‖toEuclideanLin R v‖ ≤ ‖v‖) : (1 - R * Rᴴ).PosSemidef := by
  have h1 : (1 - Rᴴ * Rᴴᴴ).PosSemidef := by
    rw [conjTranspose_conjTranspose]
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
    · rw [IsHermitian, conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose]
    · have h2 := h (WithLp.toLp 2 v)
      have h3 : ‖toEuclideanLin R (WithLp.toLp 2 v)‖ ^ 2 ≤ ‖WithLp.toLp 2 v‖ ^ 2 := by gcongr
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h3
      have e : ∀ w : n → ℂ, star w ⬝ᵥ w = ((∑ i, ‖w i‖ ^ 2 : ℝ) : ℂ) := by
        intro w
        simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_mul', Complex.ofReal_sum,
          Complex.ofReal_pow]
      have e2 : star v ⬝ᵥ (1 - Rᴴ * R) *ᵥ v = star v ⬝ᵥ v - star (R *ᵥ v) ⬝ᵥ (R *ᵥ v) := by
        rw [sub_mulVec, one_mulVec, dotProduct_sub, star_mulVec, ← mulVec_mulVec, dotProduct_mulVec _ Rᴴ]
      rw [e2, e, e, ← Complex.ofReal_sub, Complex.zero_le_real, sub_nonneg]
      simpa using h3
  simpa using contraction_symm h1

variable (C : Constants) {F : Fluid} {L : Period} {T d : ℝ}

/-- The free energy near `d`, with its derivative. -/
theorem hasDerivAt_freeEnergy (B₁ B₂ : Body F L) (hT : 0 ≤ T) (hd : 0 < d) {p₀ : ℝ}
    (h₀ : 0 < T → HasDerivAt (staticLogDet B₁ B₂) p₀ d) :
    HasDerivAt (freeEnergy C B₁ B₂ T) ((if T = 0 then 0 else C.kB * T * (p₀ / 2)) +
      ∫ x : ℝ × Plane, deriv (logDet (L.decay F x.1 x.2) (B₁.refl x.1 x.2) (B₂.refl x.1 x.2)) d
        ∂(C.freqMeasure T).prod L.zoneMeasure) d := by
  have hI := ((waveFamily C B₁ B₂ hT).hasDerivAt hd).1
  have hev : freeEnergy C B₁ B₂ T =ᶠ[𝓝 d] fun x =>
      (if T = 0 then 0 else C.kB * T * (staticLogDet B₁ B₂ x / 2)) +
      ∫ y : ℝ × Plane, logDet (L.decay F y.1 y.2) (B₁.refl y.1 y.2) (B₂.refl y.1 y.2) x
        ∂(C.freqMeasure T).prod L.zoneMeasure := by
    filter_upwards [lt_mem_nhds hd] with x hx
    exact freeEnergy_eq C B₁ B₂ hT hx
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  refine HasDerivAt.add ?_ hI
  rcases hT.eq_or_lt with h | h
  · simp only [ite_eq_left h.symm]
    exact hasDerivAt_const d 0
  · simp only [ite_eq_right h.ne']
    exact ((h₀ h).div_const 2).const_mul _

theorem pressure_bounds (B₁ B₂ : Body F L) (hT : 0 ≤ T) (hd : 0 < d) (hs : 0 < T → HasStaticLimit B₁ B₂) :
    DifferentiableAt ℝ (freeEnergy C B₁ B₂ T) d ∧
      pressure C B₁ B₂ T d ≤ spectralSum C F L T (mirrorPressure d) ∧
      -pressure C B₁ B₂ T d ≤ spectralSum C F L T (mixedPressure (d / 2)) ∧
      (B₁.Uniform → B₂.Uniform → -pressure C B₁ B₂ T d ≤ spectralSum C F L T (mixedPressure d)) := by
  have W := waveFamily C B₁ B₂ hT
  have hP := W.pressure hd
  have hU : B₁.Uniform → B₂.Uniform → _ := fun u₁ u₂ => W.uniform hd
    (by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (freqMeasure_pos C hT)] with x hx i j hij
      exact u₁ _ hx _ i j fun h => hij (by simp only [Period.decay, h]))
    (by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (freqMeasure_pos C hT)] with x hx i j hij
      exact u₂ _ hx _ i j fun h => hij (by simp only [Period.decay, h]))
  rw [spectralSum_eq C F L (decays_mirrorPressure hd) hT, spectralSum_eq C F L (decays_mixedPressure (half_pos hd)) hT,
    spectralSum_eq C F L (decays_mixedPressure hd) hT]
  rcases hT.eq_or_lt with h | h
  · have hD := hasDerivAt_freeEnergy C B₁ B₂ hT hd (p₀ := 0) fun h' => absurd h h'.ne
    refine ⟨hD.differentiableAt, ?_⟩
    rw [pressure, hD.deriv]
    simp only [ite_eq_left h.symm, zero_add]
    exact ⟨hP.2, by linarith [hP.1], fun u₁ u₂ => by linarith [hU u₁ u₂]⟩
  · obtain ⟨p₀, h₀, ha, hb, hc⟩ := static_pressure (hs h) hd
    have hD := hasDerivAt_freeEnergy C B₁ B₂ hT hd fun _ => h₀
    have hk : 0 < C.kB * T := mul_pos C.kB_pos h
    refine ⟨hD.differentiableAt, ?_⟩
    rw [pressure, hD.deriv]
    simp only [ite_eq_right h.ne']
    refine ⟨add_le_add (mul_le_mul_of_nonneg_left (by linarith) hk.le) hP.2, ?_, fun u₁ u₂ => ?_⟩
    · have h3 : C.kB * T * (-p₀ / 2) ≤
          C.kB * T * ((L.mean fun q => ∑' j, mixedPressure (d / 2) (L.decay F 0 q j)) / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hk.le
      linarith [hP.1]
    · have h3 : C.kB * T * (-p₀ / 2) ≤ C.kB * T * ((L.mean fun q => ∑' j, mixedPressure d (L.decay F 0 q j)) / 2) :=
        mul_le_mul_of_nonneg_left (by linarith [hc u₁ u₂]) hk.le
      linarith [hU u₁ u₂]

/-- Two ideal magnetic mirrors have the same round trip as two ideal electric ones. -/
theorem freeEnergy_magnetic (F : Fluid) (L : Period) (T : ℝ) :
    freeEnergy C (magneticMirror F L) (magneticMirror F L) T = freeEnergy C (electricMirror F L) (electricMirror F L) T := by
  have h : ∀ d, zoneLogDet (magneticMirror F L) (magneticMirror F L) d =
      zoneLogDet (electricMirror F L) (electricMirror F L) d := fun d => by
    have hr : ∀ p : L.Wave → ℝ, roundTrip p LinearMap.id LinearMap.id = roundTrip p (-LinearMap.id) (-LinearMap.id) :=
      fun p => by
        funext i j
        simp [roundTrip, entry]
    funext ξ
    simp only [zoneLogDet, logDet, magneticMirror, electricMirror, hr]
  funext d
  simp only [freeEnergy, staticLogDet, h]

/-- The sums and integrals in the scattering formula converge. -/
theorem scattering_converges (B₁ B₂ : Body F L) (hd : 0 < d) :
    (∀ ξ, 0 < ξ → IntegrableOn (fun q => logDet (L.decay F ξ q) (B₁.refl ξ q) (B₂.refl ξ q) d) L.zone) ∧
      (0 < T → Summable fun n : ℕ => zoneLogDet B₁ B₂ d (C.freq T (n + 1))) ∧
      IntegrableOn (zoneLogDet B₁ B₂ d) (Ioi 0) := by
  refine ⟨fun ξ hξ => ?_, fun hT => ?_, ?_⟩
  · have h := (waveFamily_zone B₁ B₂ hξ).integrable_logDet hd
    have hc : ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ 2) ≠ 0 := by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]
      positivity
    exact (integrable_smul_measure hc ENNReal.ofReal_ne_top).1 h
  · have h := ((waveFamily C B₁ B₂ hT.le).integrable_logDet hd).integral_prod_left
    have hk : ENNReal.ofReal (C.kB * T) ≠ 0 := by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]
      exact mul_pos C.kB_pos hT
    rw [Constants.freqMeasure, ite_eq_right hT.ne', integrable_smul_measure hk ENNReal.ofReal_ne_top] at h
    have h2 := (hasSum_integral_measure h).summable
    simp only [integral_dirac] at h2
    exact h2.congr fun n => (mean_eq _).symm
  · have h := ((waveFamily C B₁ B₂ le_rfl).integrable_logDet hd).integral_prod_left
    have hk : ENNReal.ofReal (C.hbar / (2 * Real.pi)) ≠ 0 := by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]
      exact div_pos C.hbar_pos (by positivity)
    rw [Constants.freqMeasure, ite_eq_left rfl, integrable_smul_measure hk ENNReal.ofReal_ne_top] at h
    exact h.congr (Eventually.of_forall fun ξ => (mean_eq _).symm)

open scoped Classical in
/-- The series of the determinant converges absolutely, and the determinant is not 0. -/
theorem det_converges (B₁ B₂ : Body F L) {ξ : ℝ} (hξ : 0 < ξ) (hd : 0 < d) :
    ∀ᵐ q ∂volume.restrict L.zone,
      (∀ i j, Summable fun k => ‖entry (B₁.refl ξ q) i k * (Real.exp (-(L.decay F ξ q k * d)) : ℂ) *
        entry (B₂.refl ξ q) k j‖) ∧
      (Summable fun S : Finset L.Wave => ‖(Matrix.of fun i j : S => roundTrip (fun j =>
        Real.exp (-(L.decay F ξ q j * d))) (B₁.refl ξ q) (B₂.refl ξ q) i j).det‖) ∧
      fredholmDet (roundTrip (fun j => Real.exp (-(L.decay F ξ q j * d))) (B₁.refl ξ q) (B₂.refl ξ q)) ≠ 0 := by
  have W := waveFamily_zone B₁ B₂ hξ
  have hc : ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ 2) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have hs := (Measure.ae_ennreal_smul_measure_iff hc).1 W.summable
  have hp := (Measure.ae_ennreal_smul_measure_iff hc).1 W.pos
  filter_upwards [hs, hp] with q h1 h2
  have c₁ := isContraction_refl B₁ hξ q
  have c₂ := isContraction_refl B₂ hξ q
  have hle : ∀ j, ‖((Real.exp (-(L.decay F ξ q j * d)) : ℝ) : ℂ)‖ ≤ 1 := fun j => by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
    exact (mul_pos (h2 j) hd).le
  refine ⟨fun i j => ?_, ?_, fredholmDet_ne_zero c₁ c₂ h2 h1 hd⟩
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) (summable_entry_mul c₁ c₂ i j)
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) (hle k)) (norm_nonneg _)
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun S => norm_minor_le c₁ c₂ (p := fun j => ((Real.exp (-(L.decay F ξ q j * d)) : ℝ) : ℂ)) hle S) ?_
    refine summable_finsetProd_of_summable_nonneg (fun _ => norm_nonneg _) ((h1 d hd).congr fun j => ?_)
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- The sums and integrals of the ideal values converge. -/
theorem spectral_converges (F : Fluid) (L : Period) {g : ℝ → ℝ} (hg : Decays g) :
    (∀ ξ, 0 ≤ ξ → (∀ᵐ q ∂volume.restrict L.zone, Summable fun j => g (L.decay F ξ q j)) ∧
        IntegrableOn (fun q => ∑' j, g (L.decay F ξ q j)) L.zone) ∧
      (0 < T → Summable fun n : ℕ => L.mean fun q => ∑' j, g (L.decay F (C.freq T (n + 1)) q j)) ∧
      IntegrableOn (fun ξ => L.mean fun q => ∑' j, g (L.decay F ξ q j)) (Ioi 0) := by
  refine ⟨fun ξ hξ => ?_, fun hT => ?_, ?_⟩
  · have h0 : 0 ≤ F.ε ξ * F.μ ξ * ξ ^ 2 := by
      rcases hξ.eq_or_lt with h | h
      · rw [← h, zero_pow two_ne_zero, mul_zero]
      · exact mul_nonneg (mul_pos (F.ε_pos ξ h) (F.μ_pos ξ h)).le (sq_nonneg ξ)
    obtain ⟨hm, K, x, hx, hK⟩ := hg
    have hi : IntegrableOn (fun κ => g κ * κ) (Ioi (F.decayMin ξ)) := by
      refine Integrable.mono' (((integrableOn_exp_mul_Ioi (neg_lt_zero.2 hx) (F.decayMin ξ))).const_mul K)
        (hm.mul measurable_id).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with κ hκ
      have h1 := hK κ (lt_of_le_of_lt (Real.sqrt_nonneg _) hκ)
      rwa [show -(κ * x) = -x * κ by ring] at h1
    exact (integrable_zone L F hm h0 hi).symm
  · have h := (integrable_spectral C F L hg hT.le).integral_prod_left
    have hk : ENNReal.ofReal (C.kB * T) ≠ 0 := by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]
      exact mul_pos C.kB_pos hT
    rw [Constants.freqMeasure, ite_eq_right hT.ne', integrable_smul_measure hk ENNReal.ofReal_ne_top] at h
    have h2 := (hasSum_integral_measure h).summable
    simp only [integral_dirac] at h2
    exact h2.congr fun n => (mean_eq _).symm
  · have h := (integrable_spectral C F L hg le_rfl).integral_prod_left
    have hk : ENNReal.ofReal (C.hbar / (2 * Real.pi)) ≠ 0 := by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]
      exact div_pos C.hbar_pos (by positivity)
    rw [Constants.freqMeasure, ite_eq_left rfl, integrable_smul_measure hk ENNReal.ofReal_ne_top] at h
    exact h.congr (Eventually.of_forall fun ξ => (mean_eq _).symm)

end CasimirCeiling
