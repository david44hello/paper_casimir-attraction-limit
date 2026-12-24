-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CasimirCeiling.Proofs.Thermal
public import CasimirCeiling.Proofs.Limits

/-!
# The term `n = 0`

All limits hold for the limit `ξ → 0` too, and it is differentiable.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set

namespace CasimirCeiling

variable {F : Fluid} {L : Period} {d : ℝ}

private theorem tendsto_staticLogDet {B₁ B₂ : Body F L} (h : HasStaticLimit B₁ B₂) (hd : 0 < d) :
    Tendsto (zoneLogDet B₁ B₂ d) (𝓝[>] 0) (𝓝 (staticLogDet B₁ B₂ d)) := by
  obtain ⟨ℓ, hℓ⟩ := h d hd
  rwa [staticLogDet, hℓ.limUnder_eq]

theorem static_energy {B₁ B₂ : Body F L} (h : HasStaticLimit B₁ B₂) (hd : 0 < d) :
    (L.mean fun q => ∑' j, mirrorEnergy d (L.decay F 0 q j)) ≤ staticLogDet B₁ B₂ d ∧
      staticLogDet B₁ B₂ d ≤ L.mean fun q => ∑' j, mixedEnergy d (L.decay F 0 q j) := by
  have hbound : ∀ᶠ ξ in 𝓝[>] (0 : ℝ),
      (L.mean fun q => ∑' j, mirrorEnergy d (L.decay F ξ q j)) ≤ zoneLogDet B₁ B₂ d ξ ∧
        zoneLogDet B₁ B₂ d ξ ≤ L.mean fun q => ∑' j, mixedEnergy d (L.decay F ξ q j) :=
    eventually_of_mem self_mem_nhdsWithin fun ξ hξ => by
      simpa only [zoneLogDet, mean_eq] using (waveFamily_zone B₁ B₂ (mem_Ioi.mp hξ)).energy hd
  exact ⟨le_of_tendsto_of_tendsto (tendsto_mean_spectral F L (decays_mirrorEnergy hd))
      (tendsto_staticLogDet h hd) (hbound.mono fun _ h => h.1),
    le_of_tendsto_of_tendsto (tendsto_staticLogDet h hd)
      (tendsto_mean_spectral F L (decays_mixedEnergy hd)) (hbound.mono fun _ h => h.2)⟩

theorem static_pressure {B₁ B₂ : Body F L} (h : HasStaticLimit B₁ B₂) (hd : 0 < d) :
    ∃ p, HasDerivAt (staticLogDet B₁ B₂) p d ∧
      -(L.mean fun q => ∑' j, mixedPressure (d / 2) (L.decay F 0 q j)) ≤ p ∧
      p ≤ (L.mean fun q => ∑' j, mirrorPressure d (L.decay F 0 q j)) ∧
      (B₁.Uniform → B₂.Uniform → -(L.mean fun q => ∑' j, mixedPressure d (L.decay F 0 q j)) ≤ p) := by
  let f : ℝ → ℝ → ℝ := fun ξ x =>
    ∫ q, deriv (logDet (L.decay F ξ q) (B₁.refl ξ q) (B₂.refl ξ q)) x ∂L.zoneMeasure
  let M : ℝ → ℝ := fun ξ =>
    (L.mean fun q => ∑' j, mirrorPressure (d / 2) (L.decay F ξ q j)) +
      (L.mean fun q => ∑' j, mixedPressure (d / 4) (L.decay F ξ q j))
  have hd2 : 0 < d / 2 := by positivity
  have hd4 : 0 < d / 4 := by positivity
  have hM : Tendsto M (𝓝[>] 0) (𝓝 (M 0)) :=
    (tendsto_mean_spectral F L (decays_mirrorPressure hd2)).add
      (tendsto_mean_spectral F L (decays_mixedPressure hd4))
  have hM_le : ∀ᶠ ξ in 𝓝[>] (0 : ℝ), M ξ ≤ M 0 + 1 :=
    hM.eventually (Iic_mem_nhds (by linarith : M 0 < M 0 + 1))
  have hpos : ∀ᶠ ξ in 𝓝[>] (0 : ℝ), 0 < ξ :=
    eventually_of_mem self_mem_nhdsWithin fun _ hξ => mem_Ioi.mp hξ
  have hf : ∀ᶠ ξ in 𝓝[>] (0 : ℝ), ∀ x, |x - d| ≤ d / 4 →
      HasDerivAt (fun y => zoneLogDet B₁ B₂ y ξ) (f ξ x) x ∧
        |f ξ x - f ξ d| ≤ 8 / d * (M 0 + 1) * |x - d| := by
    filter_upwards [hpos, hM_le] with ξ hξ hMξ x hx
    have hxpos : 0 < x := by linarith [(abs_le.mp hx).1]
    have hwf := waveFamily_zone B₁ B₂ hξ
    refine ⟨?_, ?_⟩
    · simpa only [zoneLogDet, mean_eq] using (hwf.hasDerivAt hxpos).1
    · calc |f ξ x - f ξ d|
          ≤ 8 / d * (∫ q, ∑' j, mirrorPressure (d / 2) (L.decay F ξ q j) ∂L.zoneMeasure +
              ∫ q, ∑' j, mixedPressure (d / 4) (L.decay F ξ q j) ∂L.zoneMeasure) * |x - d| :=
            hwf.lipschitz hd hx
        _ = 8 / d * M ξ * |x - d| := by simp only [M, mean_eq]
        _ ≤ 8 / d * (M 0 + 1) * |x - d| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hMξ (by positivity))
              (abs_nonneg _)
  obtain ⟨p, hp, hfp⟩ := hasDerivAt_of_tendsto
    (J := fun ξ x => zoneLogDet B₁ B₂ x ξ) (f := f) (δ := d / 4) (C := 8 / d * (M 0 + 1))
    hd4
    (fun x hx => tendsto_staticLogDet h (by linarith [(abs_le.mp hx).1]))
    hf
  have hp_bounds : ∀ᶠ ξ in 𝓝[>] (0 : ℝ),
      -(L.mean fun q => ∑' j, mixedPressure (d / 2) (L.decay F ξ q j)) ≤ f ξ d ∧
        f ξ d ≤ L.mean fun q => ∑' j, mirrorPressure d (L.decay F ξ q j) := by
    filter_upwards [hpos] with ξ hξ
    simpa only [mean_eq] using (waveFamily_zone B₁ B₂ hξ).pressure hd
  refine ⟨p, hp, ?_, ?_, ?_⟩
  · exact le_of_tendsto_of_tendsto
      (tendsto_mean_spectral F L (decays_mixedPressure hd2)).neg hfp
      (hp_bounds.mono fun _ h => h.1)
  · exact le_of_tendsto_of_tendsto hfp
      (tendsto_mean_spectral F L (decays_mirrorPressure hd))
      (hp_bounds.mono fun _ h => h.2)
  · intro hU₁ hU₂
    have hunif : ∀ᶠ ξ in 𝓝[>] (0 : ℝ),
        -(L.mean fun q => ∑' j, mixedPressure d (L.decay F ξ q j)) ≤ f ξ d := by
      filter_upwards [hpos] with ξ hξ
      have hwf := waveFamily_zone B₁ B₂ hξ
      have hR₁ : ∀ᵐ q ∂L.zoneMeasure, ∀ i j,
          L.decay F ξ q i ≠ L.decay F ξ q j → entry (B₁.refl ξ q) i j = 0 :=
        Eventually.of_forall fun q i j hij =>
          hU₁ ξ hξ q i j fun heq => hij (by simp [Period.decay, heq])
      have hR₂ : ∀ᵐ q ∂L.zoneMeasure, ∀ i j,
          L.decay F ξ q i ≠ L.decay F ξ q j → entry (B₂.refl ξ q) i j = 0 :=
        Eventually.of_forall fun q i j hij =>
          hU₂ ξ hξ q i j fun heq => hij (by simp [Period.decay, heq])
      simpa only [mean_eq] using hwf.uniform hd hR₁ hR₂
    exact le_of_tendsto_of_tendsto
      (tendsto_mean_spectral F L (decays_mixedPressure hd)).neg hfp hunif

private theorem entry_id {ι : Type*} [DecidableEq ι] (i j : ι) :
    entry (LinearMap.id : Amp ι →ₗ[ℂ] Amp ι) i j = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h; simp [entry]
  · simp [entry, h]

private theorem entry_neg_id {ι : Type*} [DecidableEq ι] (i j : ι) :
    entry (-LinearMap.id : Amp ι →ₗ[ℂ] Amp ι) i j = if i = j then -1 else 0 := by
  by_cases h : i = j
  · subst h; simp [entry]
  · simp [entry, h]

private theorem norm_ofReal_pos {r : ℝ} (hr : 0 < r) : ‖(r : ℂ)‖ = r := by
  simp [Real.norm_eq_abs, abs_of_pos hr]

private theorem logDet_diag {ι : Type*} [DecidableEq ι] {κ : ι → ℝ} {R₁ R₂ : Amp ι →ₗ[ℂ] Amp ι}
    {d s : ℝ} (h₁ : IsContraction R₁) (h₂ : IsContraction R₂) (hs1 : s = 1 ∨ s = -1)
    (hR₁ : ∀ i j, entry R₁ i j = if i = j then -1 else 0)
    (hR₂ : ∀ i j, entry R₂ i j = if i = j then -(s : ℂ) else 0)
    (hκ : ∀ j, 0 < κ j)
    (hs : ∀ x : ℝ, 0 < x → Summable fun j => Real.exp (-(κ j * x))) (hd : 0 < d) :
    logDet κ R₁ R₂ d = ∑' j, Real.log (1 - s * Real.exp (-(2 * κ j * d))) := by
  let p : ι → ℂ := fun j => (Real.exp (-(κ j * d)) : ℂ)
  have hS₁ (S : Finset ι) : sect R₁ S = Matrix.diagonal (fun _ : S => (-1 : ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst h; simp [sect, hR₁]
    · have h' : (i : ι) ≠ (j : ι) := mt Subtype.ext h
      simp [sect, hR₁, Matrix.diagonal_apply, h, h']
  have hS₂ (S : Finset ι) : sect R₂ S = Matrix.diagonal (fun _ : S => -(s : ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst h; simp [sect, hR₂]
    · have h' : (i : ι) ≠ (j : ι) := mt Subtype.ext h
      simp [sect, hR₂, Matrix.diagonal_apply, h, h']
  have hmat (S : Finset ι) :
      1 - Matrix.diagonal (fun j : S => p j) * sect R₁ S *
        (Matrix.diagonal (fun j : S => p j) * sect R₂ S) =
      Matrix.diagonal (fun j : S => 1 - (s : ℂ) * (p j * p j)) := by
    rw [hS₁ S, hS₂ S, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h; simp; ring
    · simp [Matrix.one_apply, Matrix.diagonal_apply, h]
  have hdet (S : Finset ι) :
      (1 - Matrix.diagonal (fun j : S => p j) * sect R₁ S *
        (Matrix.diagonal (fun j : S => p j) * sect R₂ S)).det =
      ∏ j ∈ S, (1 - (s : ℂ) * (p j * p j)) := by
    rw [hmat S, Matrix.det_diagonal, Finset.prod_coe_sort S (fun j => 1 - (s : ℂ) * (p j * p j))]
  have hp_sq (j : ι) : p j * p j = (Real.exp (-(2 * κ j * d)) : ℂ) := by
    have hmul : Real.exp (-(κ j * d)) * Real.exp (-(κ j * d)) = Real.exp (-(2 * κ j * d)) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [p, ← Complex.ofReal_mul, hmul]
  have hpos_fac (j : ι) : 0 < 1 - s * Real.exp (-(2 * κ j * d)) := by
    have hexp_pos : 0 < Real.exp (-(2 * κ j * d)) := Real.exp_pos _
    have hexp_lt : Real.exp (-(2 * κ j * d)) < 1 := by
      rw [Real.exp_lt_one_iff]
      have := hκ j
      nlinarith
    rcases hs1 with rfl | rfl <;> linarith
  have hlog_prod (S : Finset ι) :
      Real.log ‖∏ j ∈ S, (1 - (s : ℂ) * (p j * p j))‖ =
        ∑ j ∈ S, Real.log (1 - s * Real.exp (-(2 * κ j * d))) := by
    have hnorm : ‖∏ j ∈ S, (1 - (s : ℂ) * (p j * p j))‖ =
        ∏ j ∈ S, (1 - s * Real.exp (-(2 * κ j * d))) := by
      rw [norm_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [hp_sq j, ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub]
      exact norm_ofReal_pos (hpos_fac j)
    rw [hnorm]
    clear hnorm
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha,
        Real.log_mul (ne_of_gt (hpos_fac a))
          (ne_of_gt (Finset.prod_pos fun j _ => hpos_fac j)), ih]
  have hp_norm (j : ι) : ‖p j‖ = Real.exp (-(κ j * d)) :=
    norm_ofReal_pos (Real.exp_pos _)
  have hp_le (j : ι) : ‖p j‖ ≤ 1 := by
    rw [hp_norm j, Real.exp_le_one_iff]
    have := hκ j
    nlinarith
  have hps : Summable fun j => ‖p j‖ := by
    simpa only [hp_norm] using hs d hd
  have htend := tendsto_finite_det h₁ h₂ hp_le hps
  have hrt : roundTripC p R₁ R₂ = roundTrip (fun j => Real.exp (-(κ j * d))) R₁ R₂ :=
    (roundTrip_eq (fun j => Real.exp (-(κ j * d))) R₁ R₂).symm
  rw [hrt] at htend
  have hne : fredholmDet (roundTrip (fun j => Real.exp (-(κ j * d))) R₁ R₂) ≠ 0 :=
    fredholmDet_ne_zero h₁ h₂ hκ hs hd
  have hcont : ContinuousAt (fun z : ℂ => Real.log ‖z‖)
      (fredholmDet (roundTrip (fun j => Real.exp (-(κ j * d))) R₁ R₂)) :=
    (Real.continuousAt_log (norm_ne_zero_iff.mpr hne)).comp continuous_norm.continuousAt
  have hsum : HasSum (fun j => Real.log (1 - s * Real.exp (-(2 * κ j * d)))) (logDet κ R₁ R₂ d) :=
    (hcont.tendsto.comp htend).congr fun S => by
      dsimp only [Function.comp_apply]
      rw [hdet S, hlog_prod S]
  exact hsum.tsum_eq.symm

theorem hasStaticLimit_electric (F : Fluid) (L : Period) :
    HasStaticLimit (electricMirror F L) (electricMirror F L) := by
  classical
  intro d hd
  refine ⟨L.mean fun q => ∑' j, mirrorEnergy d (L.decay F 0 q j), ?_⟩
  refine (tendsto_mean_spectral F L (decays_mirrorEnergy hd)).congr' ?_
  refine eventually_of_mem self_mem_nhdsWithin fun ξ hξ => ?_
  have hwf := waveFamily_zone (electricMirror F L) (electricMirror F L) (mem_Ioi.mp hξ)
  simp only [zoneLogDet, mean_eq]
  refine integral_congr_ae ?_
  filter_upwards [hwf.pos, hwf.summable] with q hq hqs
  have hlog := logDet_diag (ι := L.Wave) (R₁ := -LinearMap.id) (R₂ := -LinearMap.id) (s := 1)
    (fun a => by simp) (fun a => by simp) (Or.inl rfl)
    entry_neg_id entry_neg_id hq hqs hd
  simpa [electricMirror, mirrorEnergy] using hlog.symm

theorem hasStaticLimit_mixed (F : Fluid) (L : Period) :
    HasStaticLimit (electricMirror F L) (magneticMirror F L) := by
  classical
  intro d hd
  refine ⟨L.mean fun q => ∑' j, mixedEnergy d (L.decay F 0 q j), ?_⟩
  refine (tendsto_mean_spectral F L (decays_mixedEnergy hd)).congr' ?_
  refine eventually_of_mem self_mem_nhdsWithin fun ξ hξ => ?_
  have hwf := waveFamily_zone (electricMirror F L) (magneticMirror F L) (mem_Ioi.mp hξ)
  simp only [zoneLogDet, mean_eq]
  refine integral_congr_ae ?_
  filter_upwards [hwf.pos, hwf.summable] with q hq hqs
  have hlog := logDet_diag (ι := L.Wave) (R₁ := -LinearMap.id) (R₂ := LinearMap.id) (s := -1)
    (fun a => by simp) (fun a => by simp) (Or.inr rfl)
    entry_neg_id (fun i j => by simpa using entry_id i j) hq hqs hd
  simpa [electricMirror, magneticMirror, mixedEnergy] using hlog.symm

end CasimirCeiling
