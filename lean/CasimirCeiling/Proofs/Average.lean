-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CasimirCeiling.Proofs.Lipschitz

/-!
# Averages over frequencies and Bloch vectors

The limits of Theorems 3.1, 3.2, 3.4 and Proposition 3.5 for the integral of `ln |det (1 - P R₁ P R₂)|` over any measure on the
parameters of the waves.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set

namespace CasimirCeiling

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type*}

/-- A family of waves and of two passive bodies over the parameters `ω ∈ Ω`, for which the energy between ideal
mirrors is finite. -/
structure WaveFamily (m : Measure Ω) (κ : Ω → ι → ℝ) (R₁ R₂ : Ω → Amp ι →ₗ[ℂ] Amp ι) : Prop where
  measurable_decay : ∀ j, Measurable fun ω => κ ω j
  measurable₁ : ∀ i j, Measurable fun ω => entry (R₁ ω) i j
  measurable₂ : ∀ i j, Measurable fun ω => entry (R₂ ω) i j
  pos : ∀ᵐ ω ∂m, ∀ j, 0 < κ ω j
  contraction₁ : ∀ᵐ ω ∂m, IsContraction (R₁ ω)
  contraction₂ : ∀ᵐ ω ∂m, IsContraction (R₂ ω)
  summable : ∀ᵐ ω ∂m, ∀ x : ℝ, 0 < x → Summable fun j => Real.exp (-(κ ω j * x))
  integrable : ∀ x : ℝ, 0 < x → Integrable (fun ω => ∑' j, mirrorEnergy x (κ ω j)) m

variable [Countable ι] {m : Measure Ω} {κ : Ω → ι → ℝ} {R₁ R₂ : Ω → Amp ι →ₗ[ℂ] Amp ι} {d : ℝ}

namespace WaveFamily

private lemma aemeasurable_finset_sum {α E : Type*}
    [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (s : Finset α) {f : α → Ω → E} (hf : ∀ i ∈ s, AEMeasurable (f i) m) :
    AEMeasurable (fun ω => ∑ i ∈ s, f i ω) m := by
  induction s using Finset.cons_induction with
  | empty =>
    simpa only [Finset.sum_empty] using (aemeasurable_const : AEMeasurable (fun _ : Ω => (0 : E)) m)
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    exact (hf a (Finset.mem_cons.mpr (Or.inl rfl))).add
      (ih fun i hi => hf i (Finset.mem_cons.mpr (Or.inr hi)))

private lemma aemeasurable_finset_prod {α : Type*}
    (s : Finset α) {f : α → Ω → ℂ} (hf : ∀ i ∈ s, AEMeasurable (f i) m) :
    AEMeasurable (fun ω => ∏ i ∈ s, f i ω) m := by
  induction s using Finset.cons_induction with
  | empty =>
    simpa only [Finset.prod_empty] using (aemeasurable_const : AEMeasurable (fun _ : Ω => (1 : ℂ)) m)
  | cons a s ha ih =>
    simp only [Finset.prod_cons]
    exact (hf a (Finset.mem_cons.mpr (Or.inl rfl))).mul
      (ih fun i hi => hf i (Finset.mem_cons.mpr (Or.inr hi)))

private lemma aemeasurable_tsum {α E : Type*} [Countable α]
    [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {f : Ω → α → E}
    (hf : ∀ j, AEMeasurable (fun ω => f ω j) m)
    (hs : ∀ᵐ ω ∂m, Summable (f ω)) :
    AEMeasurable (fun ω => ∑' j, f ω j) m := by
  refine aemeasurable_of_tendsto_metrizable_ae atTop
    (f := fun (S : Finset α) (ω : Ω) => ∑ j ∈ S, f ω j)
    (fun S => aemeasurable_finset_sum S fun j _ => hf j) ?_
  filter_upwards [hs] with ω hω
  exact hω.hasSum

private lemma tsum_le_tsum_of_le {α : Type*} {f g : α → ℝ}
    (hf : Summable f) (hg : Summable g) (h : ∀ i, f i ≤ g i) :
    ∑' i, f i ≤ ∑' i, g i :=
  le_of_tendsto_of_tendsto hf.hasSum hg.hasSum
    (Eventually.of_forall fun S => Finset.sum_le_sum fun i _ => h i)

private lemma summable_finsetProd {α : Type*} {f : α → ℝ}
    (hf0 : ∀ i, 0 ≤ f i) (hf : Summable f) :
    Summable fun S : Finset α => ∏ i ∈ S, f i := by
  classical
  refine summable_of_sum_le (fun S => Finset.prod_nonneg fun i _ => hf0 i)
    (fun T => show ∑ S ∈ T, ∏ i ∈ S, f i ≤ Real.exp (∑' i, f i) from ?_)
  set U : Finset α := T.biUnion id
  calc ∑ S ∈ T, ∏ i ∈ S, f i
      ≤ ∑ S ∈ U.powerset, ∏ i ∈ S, f i := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_
          (fun S _ _ => Finset.prod_nonneg fun i _ => hf0 i)
        intro S hS
        exact Finset.mem_powerset.mpr fun x hx => Finset.mem_biUnion.mpr ⟨S, hS, hx⟩
    _ = ∏ i ∈ U, (f i + 1) := by
        rw [Finset.prod_add f (fun _ => 1) U]
        simp
    _ ≤ ∏ i ∈ U, Real.exp (f i) := by
        have hprod : ∀ s : Finset α, ∏ i ∈ s, (f i + 1) ≤ ∏ i ∈ s, Real.exp (f i) := by
          intro s
          induction s using Finset.cons_induction with
          | empty => simp
          | cons a s ha ih =>
            rw [Finset.prod_cons, Finset.prod_cons]
            calc (f a + 1) * ∏ i ∈ s, (f i + 1)
                ≤ Real.exp (f a) * ∏ i ∈ s, (f i + 1) :=
                  mul_le_mul_of_nonneg_right (Real.add_one_le_exp (f a))
                    (Finset.prod_nonneg fun i _ => add_nonneg (hf0 i) zero_le_one)
              _ ≤ Real.exp (f a) * ∏ i ∈ s, Real.exp (f i) :=
                  mul_le_mul_of_nonneg_left ih (Real.exp_nonneg _)
        exact hprod U
    _ = Real.exp (∑ i ∈ U, f i) := (Real.exp_sum U f).symm
    _ ≤ Real.exp (∑' i, f i) := Real.exp_le_exp.mpr <|
        ge_of_tendsto hf.hasSum <| eventually_atTop.mpr
          ⟨U, fun V hUV => Finset.sum_le_sum_of_subset_of_nonneg hUV fun i _ _ => hf0 i⟩

private lemma summable_mixedEnergy {α : Type*} {κ' : α → ℝ} {x : ℝ}
    (hκ : ∀ j, 0 < κ' j) (hs : ∀ y : ℝ, 0 < y → Summable fun j => Real.exp (-(κ' j * y)))
    (hx : 0 < x) : Summable fun j => mixedEnergy x (κ' j) :=
  Summable.of_nonneg_of_le (fun j => (mixedEnergy_bounds hx (hκ j)).1)
    (fun j => (mixedEnergy_bounds hx (hκ j)).2) (hs x hx)

private lemma summable_mirrorPressure {α : Type*} {κ' : α → ℝ} {x : ℝ}
    (hκ : ∀ j, 0 < κ' j) (hs : ∀ y : ℝ, 0 < y → Summable fun j => Real.exp (-(κ' j * y)))
    (hx : 0 < x) : Summable fun j => mirrorPressure x (κ' j) :=
  Summable.of_nonneg_of_le (fun j => (mirrorPressure_bounds hx (hκ j)).1)
    (fun j => by simpa only [div_eq_inv_mul] using (mirrorPressure_bounds hx (hκ j)).2)
    ((hs x hx).mul_left x⁻¹)

private lemma summable_mixedPressure {α : Type*} {κ' : α → ℝ} {x : ℝ}
    (hκ : ∀ j, 0 < κ' j) (hs : ∀ y : ℝ, 0 < y → Summable fun j => Real.exp (-(κ' j * y)))
    (hx : 0 < x) : Summable fun j => mixedPressure x (κ' j) :=
  Summable.of_nonneg_of_le (fun j => (mixedPressure_bounds hx (hκ j)).1)
    (fun j => by simpa only [div_eq_inv_mul] using (mixedPressure_bounds hx (hκ j)).2)
    ((hs x hx).mul_left x⁻¹)

private lemma integrable_exp (h : WaveFamily m κ R₁ R₂) {x : ℝ} (hx : 0 < x) :
    Integrable (fun ω => ∑' j, Real.exp (-(κ ω j * x))) m := by
  refine (h.integrable (x / 2) (half_pos hx)).neg.mono' ?_ ?_
  · exact (aemeasurable_tsum (fun j => (Real.continuous_exp.measurable.comp
      (((h.measurable_decay j).mul_const x).neg)).aemeasurable)
      (h.summable.mono fun ω hω => hω x hx)).aestronglyMeasurable
  · filter_upwards [h.pos, h.summable] with ω hpos hsum
    simp only [Pi.neg_apply]
    rw [Real.norm_of_nonneg (tsum_nonneg fun j => Real.exp_nonneg _), ← tsum_neg]
    refine tsum_le_tsum_of_le (hsum x hx) (summable_mirrorEnergy hpos hsum (half_pos hx)).neg fun j => ?_
    have hb := (mirrorEnergy_bounds (half_pos hx) (hpos j)).1
    have hmul : 2 * κ ω j * (x / 2) = κ ω j * x := by ring
    rwa [hmul] at hb

private lemma aemeasurable_roundTrip (h : WaveFamily m κ R₁ R₂) (hd : 0 < d) (i j : ι) :
    AEMeasurable
      (fun ω => roundTrip (fun k => Real.exp (-(κ ω k * d))) (R₁ ω) (R₂ ω) i j) m := by
  have hexp : ∀ k, Measurable fun ω => (Real.exp (-(κ ω k * d)) : ℂ) := fun k =>
    Complex.continuous_ofReal.measurable.comp
      (Real.continuous_exp.measurable.comp (((h.measurable_decay k).mul_const d).neg))
  refine (hexp i).aemeasurable.mul ?_
  refine aemeasurable_tsum
    (fun k => (((h.measurable₁ i k).mul (hexp k)).mul (h.measurable₂ k j)).aemeasurable) ?_
  filter_upwards [h.pos, h.contraction₁, h.contraction₂] with ω hpos h₁ h₂
  refine Summable.of_norm_bounded (summable_entry_mul h₁ h₂ i j) fun k => ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have he : Real.exp (-(κ ω k * d)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hpos k])
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) he) (norm_nonneg _)

theorem integrable_mixedEnergy (h : WaveFamily m κ R₁ R₂) (hd : 0 < d) :
    Integrable (fun ω => ∑' j, mixedEnergy d (κ ω j)) m := by
  refine (h.integrable_exp hd).mono' ?_ ?_
  · refine (aemeasurable_tsum (fun j => (Real.measurable_log.comp
      (measurable_const.add (Real.continuous_exp.measurable.comp
        (((h.measurable_decay j).const_mul 2).mul_const d).neg))).aemeasurable) ?_).aestronglyMeasurable
    filter_upwards [h.pos, h.summable] with ω hpos hsum
    exact summable_mixedEnergy hpos hsum hd
  · filter_upwards [h.pos, h.summable] with ω hpos hsum
    rw [Real.norm_of_nonneg (tsum_nonneg fun j => (mixedEnergy_bounds hd (hpos j)).1)]
    exact tsum_le_tsum_of_le (summable_mixedEnergy hpos hsum hd) (hsum d hd)
      fun j => (mixedEnergy_bounds hd (hpos j)).2

theorem integrable_mirrorPressure (h : WaveFamily m κ R₁ R₂) (hd : 0 < d) :
    Integrable (fun ω => ∑' j, mirrorPressure d (κ ω j)) m := by
  refine ((h.integrable_exp hd).const_mul d⁻¹).mono' ?_ ?_
  · refine (aemeasurable_tsum (fun j => (((h.measurable_decay j).const_mul 2).div
      ((Real.continuous_exp.measurable.comp
        (((h.measurable_decay j).const_mul 2).mul_const d)).sub measurable_const)).aemeasurable)
      ?_).aestronglyMeasurable
    filter_upwards [h.pos, h.summable] with ω hpos hsum
    exact summable_mirrorPressure hpos hsum hd
  · filter_upwards [h.pos, h.summable] with ω hpos hsum
    rw [Real.norm_of_nonneg (tsum_nonneg fun j => (mirrorPressure_bounds hd (hpos j)).1)]
    rw [← ((hsum d hd).hasSum.mul_left d⁻¹).tsum_eq]
    exact tsum_le_tsum_of_le (summable_mirrorPressure hpos hsum hd) ((hsum d hd).mul_left d⁻¹)
      fun j => by simpa only [div_eq_inv_mul] using (mirrorPressure_bounds hd (hpos j)).2

theorem integrable_mixedPressure (h : WaveFamily m κ R₁ R₂) (hd : 0 < d) :
    Integrable (fun ω => ∑' j, mixedPressure d (κ ω j)) m := by
  refine ((h.integrable_exp hd).const_mul d⁻¹).mono' ?_ ?_
  · refine (aemeasurable_tsum (fun j => (((h.measurable_decay j).const_mul 2).div
      ((Real.continuous_exp.measurable.comp
        (((h.measurable_decay j).const_mul 2).mul_const d)).add measurable_const)).aemeasurable)
      ?_).aestronglyMeasurable
    filter_upwards [h.pos, h.summable] with ω hpos hsum
    exact summable_mixedPressure hpos hsum hd
  · filter_upwards [h.pos, h.summable] with ω hpos hsum
    rw [Real.norm_of_nonneg (tsum_nonneg fun j => (mixedPressure_bounds hd (hpos j)).1)]
    rw [← ((hsum d hd).hasSum.mul_left d⁻¹).tsum_eq]
    exact tsum_le_tsum_of_le (summable_mixedPressure hpos hsum hd) ((hsum d hd).mul_left d⁻¹)
      fun j => by simpa only [div_eq_inv_mul] using (mixedPressure_bounds hd (hpos j)).2

theorem aemeasurable_logDet (h : WaveFamily m κ R₁ R₂) (hd : 0 < d) :
    AEMeasurable (fun ω => logDet (κ ω) (R₁ ω) (R₂ ω) d) m := by
  classical
  have hrt : ∀ i j, AEMeasurable
      (fun ω => roundTrip (fun k => Real.exp (-(κ ω k * d))) (R₁ ω) (R₂ ω) i j) m :=
    fun i j => h.aemeasurable_roundTrip hd i j
  have hfred : AEMeasurable
      (fun ω => fredholmDet (roundTrip (fun k => Real.exp (-(κ ω k * d))) (R₁ ω) (R₂ ω))) m := by
    simp only [fredholmDet]
    refine aemeasurable_tsum (fun S => ?_) ?_
    · refine aemeasurable_const.mul ?_
      simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul, Matrix.of_apply]
      refine aemeasurable_finset_sum Finset.univ fun σ _ => aemeasurable_const.mul ?_
      refine aemeasurable_finset_prod Finset.univ fun i _ => ?_
      exact hrt (σ i).1 i.1
    · filter_upwards [h.pos, h.contraction₁, h.contraction₂, h.summable] with ω hpos h₁ h₂ hsum
      refine Summable.of_norm_bounded
        (summable_finsetProd (fun j => Real.exp_nonneg _) (hsum d hd)) fun S => ?_
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, roundTrip_eq]
      let pC : ι → ℂ := fun j => (Real.exp (-(κ ω j * d)) : ℂ)
      have hpC : ∀ j, ‖pC j‖ ≤ 1 := fun j => by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_one_iff.mpr (by nlinarith [hpos j])
      have hnm := norm_minor_le h₁ h₂ hpC S
      refine (le_of_eq ?_).trans (hnm.trans_eq ?_)
      · congr!
      · refine Finset.prod_congr rfl fun j _ => ?_
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.measurable_log.comp_aemeasurable (continuous_norm.measurable.comp_aemeasurable hfred)

theorem integrable_logDet (h : WaveFamily m κ R₁ R₂) (hd : 0 < d) :
    Integrable (fun ω => logDet (κ ω) (R₁ ω) (R₂ ω) d) m := by
  refine (h.integrable d hd).neg.mono' (h.aemeasurable_logDet hd).aestronglyMeasurable ?_
  filter_upwards [h.pos, h.contraction₁, h.contraction₂, h.summable] with ω hpos h₁ h₂ hsum
  simp only [Pi.neg_apply]
  have hb := logDet_bounds h₁ h₂ hpos hsum hd
  have hmix_le : ∑' j, mixedEnergy d (κ ω j) ≤ -∑' j, mirrorEnergy d (κ ω j) := by
    rw [← tsum_neg]
    exact tsum_le_tsum_of_le (summable_mixedEnergy hpos hsum hd)
      (summable_mirrorEnergy hpos hsum hd).neg
      fun j => mixedEnergy_le_neg_mirrorEnergy hd (hpos j)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [hb.1], by linarith [hb.2, hmix_le]⟩

/-- Theorem 3.1 for averages. -/
theorem energy (h : WaveFamily m κ R₁ R₂) (hd : 0 < d) :
    ∫ ω, ∑' j, mirrorEnergy d (κ ω j) ∂m ≤ ∫ ω, logDet (κ ω) (R₁ ω) (R₂ ω) d ∂m ∧
      ∫ ω, logDet (κ ω) (R₁ ω) (R₂ ω) d ∂m ≤ ∫ ω, ∑' j, mixedEnergy d (κ ω j) ∂m := by
  refine ⟨integral_mono_ae (h.integrable d hd) (h.integrable_logDet hd) ?_,
    integral_mono_ae (h.integrable_logDet hd) (h.integrable_mixedEnergy hd) ?_⟩
  · filter_upwards [h.pos, h.contraction₁, h.contraction₂, h.summable] with ω hpos h₁ h₂ hsum
    exact (logDet_bounds h₁ h₂ hpos hsum hd).1
  · filter_upwards [h.pos, h.contraction₁, h.contraction₂, h.summable] with ω hpos h₁ h₂ hsum
    exact (logDet_bounds h₁ h₂ hpos hsum hd).2

private lemma aemeasurable_deriv_logDet (h : WaveFamily m κ R₁ R₂) (hd : 0 < d) :
    AEMeasurable (fun ω => deriv (logDet (κ ω) (R₁ ω) (R₂ ω)) d) m := by
  refine aemeasurable_of_tendsto_metrizable_ae atTop
    (f := fun (n : ℕ) (ω : Ω) =>
      ((n : ℝ) + 1) * (logDet (κ ω) (R₁ ω) (R₂ ω) (d + ((n : ℝ) + 1)⁻¹) -
        logDet (κ ω) (R₁ ω) (R₂ ω) d)) ?_ ?_
  · intro n
    have hdn : 0 < d + ((n : ℝ) + 1)⁻¹ := by positivity
    exact aemeasurable_const.mul ((h.aemeasurable_logDet hdn).sub (h.aemeasurable_logDet hd))
  · filter_upwards [h.pos, h.contraction₁, h.contraction₂, h.summable] with ω hpos h₁ h₂ hsum
    have hdiff := (logDet_differentiableAt h₁ h₂ hpos hsum hd).hasDerivAt
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hdiff
    have ht : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n => ?_⟩
      · rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
        refine ⟨N, fun n hn => ?_⟩
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr hpos), ← one_div, div_lt_iff₀ hpos]
        have hN' : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
        have hle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        have hmul : (N : ℝ) * ε ≤ (n : ℝ) * ε := mul_le_mul_of_nonneg_right hle hε.le
        linarith
      · simp only [mem_compl_iff, mem_singleton_iff]
        exact ne_of_gt (by positivity)
    simpa only [Function.comp_def, inv_inv, smul_eq_mul] using hslope.comp ht

/-- The average may be differentiated under the integral. -/
theorem hasDerivAt (h : WaveFamily m κ R₁ R₂) (hd : 0 < d) :
    HasDerivAt (fun x => ∫ ω, logDet (κ ω) (R₁ ω) (R₂ ω) x ∂m)
      (∫ ω, deriv (logDet (κ ω) (R₁ ω) (R₂ ω)) d ∂m) d ∧
    Integrable (fun ω => deriv (logDet (κ ω) (R₁ ω) (R₂ ω)) d) m := by
  have hs : Metric.ball d (d / 2) ∈ 𝓝 d := Metric.ball_mem_nhds d (half_pos hd)
  have hball : ∀ {x : ℝ}, x ∈ Metric.ball d (d / 2) → d / 2 < x := by
    intro x hx
    have hlt : |x - d| < d / 2 := by simpa only [Metric.mem_ball, Real.dist_eq] using hx
    linarith [(abs_lt.mp hlt).1]
  have hF_meas : ∀ᶠ x in 𝓝 d,
      AEStronglyMeasurable (fun ω => logDet (κ ω) (R₁ ω) (R₂ ω) x) m :=
    Filter.eventually_of_mem hs fun x hx =>
      (h.aemeasurable_logDet (by linarith [hball hx])).aestronglyMeasurable
  have hbound_int : Integrable
      (fun ω => (2 / d) * (∑' j, Real.exp (-(κ ω j * (d / 2)))) +
        (4 / d) * (∑' j, Real.exp (-(κ ω j * (d / 4))))) m :=
    ((h.integrable_exp (half_pos hd)).const_mul (2 / d)).add
      ((h.integrable_exp (by positivity)).const_mul (4 / d))
  have h_bound : ∀ᵐ ω ∂m, ∀ x ∈ Metric.ball d (d / 2),
      ‖deriv (logDet (κ ω) (R₁ ω) (R₂ ω)) x‖ ≤
        (2 / d) * (∑' j, Real.exp (-(κ ω j * (d / 2)))) +
          (4 / d) * (∑' j, Real.exp (-(κ ω j * (d / 4)))) := by
    filter_upwards [h.pos, h.contraction₁, h.contraction₂, h.summable] with ω hpos h₁ h₂ hsum
    intro x hx
    have hxd : d / 2 < x := hball hx
    have hxpos : 0 < x := by linarith
    have hx2 : 0 < x / 2 := half_pos hxpos
    have hd2 : 0 < d / 2 := half_pos hd
    have hd4 : 0 < d / 4 := by positivity
    have hxd4 : d / 4 < x / 2 := by linarith
    have hmir_le : ∑' j, mirrorPressure x (κ ω j) ≤
        (2 / d) * ∑' j, Real.exp (-(κ ω j * (d / 2))) := by
      rw [← ((hsum (d / 2) hd2).hasSum.mul_left (2 / d)).tsum_eq]
      refine tsum_le_tsum_of_le (summable_mirrorPressure hpos hsum hxpos)
        ((hsum (d / 2) hd2).mul_left (2 / d)) fun j => ?_
      calc mirrorPressure x (κ ω j)
          ≤ Real.exp (-(κ ω j * x)) / x := (mirrorPressure_bounds hxpos (hpos j)).2
        _ ≤ Real.exp (-(κ ω j * (d / 2))) / (d / 2) :=
            (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hpos j])) hxpos.le).trans
              (div_le_div_of_nonneg_left (Real.exp_nonneg _) hd2 hxd.le)
        _ = (2 / d) * Real.exp (-(κ ω j * (d / 2))) := by rw [div_div_eq_mul_div]; ring
    have hmix_le : ∑' j, mixedPressure (x / 2) (κ ω j) ≤
        (4 / d) * ∑' j, Real.exp (-(κ ω j * (d / 4))) := by
      rw [← ((hsum (d / 4) hd4).hasSum.mul_left (4 / d)).tsum_eq]
      refine tsum_le_tsum_of_le (summable_mixedPressure hpos hsum hx2)
        ((hsum (d / 4) hd4).mul_left (4 / d)) fun j => ?_
      calc mixedPressure (x / 2) (κ ω j)
          ≤ Real.exp (-(κ ω j * (x / 2))) / (x / 2) := (mixedPressure_bounds hx2 (hpos j)).2
        _ ≤ Real.exp (-(κ ω j * (d / 4))) / (d / 4) :=
            (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hpos j])) hx2.le).trans
              (div_le_div_of_nonneg_left (Real.exp_nonneg _) hd4 hxd4.le)
        _ = (4 / d) * Real.exp (-(κ ω j * (d / 4))) := by rw [div_div_eq_mul_div]; ring
    have hb := deriv_logDet_bounds h₁ h₂ hpos hsum hxpos
    have hmir0 : 0 ≤ ∑' j, mirrorPressure x (κ ω j) :=
      tsum_nonneg fun j => (mirrorPressure_bounds hxpos (hpos j)).1
    have hmix0 : 0 ≤ ∑' j, mixedPressure (x / 2) (κ ω j) :=
      tsum_nonneg fun j => (mixedPressure_bounds hx2 (hpos j)).1
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, by linarith⟩
  have h_diff : ∀ᵐ ω ∂m, ∀ x ∈ Metric.ball d (d / 2),
      HasDerivAt (fun x => logDet (κ ω) (R₁ ω) (R₂ ω) x)
        (deriv (logDet (κ ω) (R₁ ω) (R₂ ω)) x) x := by
    filter_upwards [h.pos, h.contraction₁, h.contraction₂, h.summable] with ω hpos h₁ h₂ hsum
    intro x hx
    exact (logDet_differentiableAt h₁ h₂ hpos hsum (by linarith [hball hx])).hasDerivAt
  have hres : Integrable (fun ω => deriv (logDet (κ ω) (R₁ ω) (R₂ ω)) d) m ∧
      HasDerivAt (fun x => ∫ ω, logDet (κ ω) (R₁ ω) (R₂ ω) x ∂m)
        (∫ ω, deriv (logDet (κ ω) (R₁ ω) (R₂ ω)) d ∂m) d :=
    hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas (h.integrable_logDet hd)
      (h.aemeasurable_deriv_logDet hd).aestronglyMeasurable h_bound hbound_int h_diff
  exact ⟨hres.2, hres.1⟩

/-- Theorems 3.2 and 3.4 for averages. -/
theorem pressure (h : WaveFamily m κ R₁ R₂) (hd : 0 < d) :
    -∫ ω, ∑' j, mixedPressure (d / 2) (κ ω j) ∂m ≤ ∫ ω, deriv (logDet (κ ω) (R₁ ω) (R₂ ω)) d ∂m ∧
      ∫ ω, deriv (logDet (κ ω) (R₁ ω) (R₂ ω)) d ∂m ≤ ∫ ω, ∑' j, mirrorPressure d (κ ω j) ∂m := by
  have hint := (h.hasDerivAt hd).2
  refine ⟨?_, ?_⟩
  · rw [← integral_neg]
    refine integral_mono_ae (h.integrable_mixedPressure (half_pos hd)).neg hint ?_
    filter_upwards [h.pos, h.contraction₁, h.contraction₂, h.summable] with ω hpos h₁ h₂ hsum
    exact (deriv_logDet_bounds h₁ h₂ hpos hsum hd).1
  · refine integral_mono_ae hint (h.integrable_mirrorPressure hd) ?_
    filter_upwards [h.pos, h.contraction₁, h.contraction₂, h.summable] with ω hpos h₁ h₂ hsum
    exact (deriv_logDet_bounds h₁ h₂ hpos hsum hd).2

/-- Proposition 3.5 for averages. -/
theorem uniform (h : WaveFamily m κ R₁ R₂) (hd : 0 < d)
    (hR₁ : ∀ᵐ ω ∂m, ∀ i j, κ ω i ≠ κ ω j → entry (R₁ ω) i j = 0)
    (hR₂ : ∀ᵐ ω ∂m, ∀ i j, κ ω i ≠ κ ω j → entry (R₂ ω) i j = 0) :
    -∫ ω, ∑' j, mixedPressure d (κ ω j) ∂m ≤ ∫ ω, deriv (logDet (κ ω) (R₁ ω) (R₂ ω)) d ∂m := by
  rw [← integral_neg]
  refine integral_mono_ae (h.integrable_mixedPressure hd).neg (h.hasDerivAt hd).2 ?_
  filter_upwards [h.pos, h.contraction₁, h.contraction₂, h.summable, hR₁, hR₂] with
    ω hpos h₁ h₂ hsum hr₁ hr₂
  exact deriv_logDet_uniform h₁ h₂ hpos hsum hd hr₁ hr₂

/-- The derivative of the average does not change fast. -/
theorem lipschitz (h : WaveFamily m κ R₁ R₂) (hd : 0 < d) {x : ℝ} (hx : |x - d| ≤ d / 4) :
    |∫ ω, deriv (logDet (κ ω) (R₁ ω) (R₂ ω)) x ∂m - ∫ ω, deriv (logDet (κ ω) (R₁ ω) (R₂ ω)) d ∂m| ≤
      8 / d * (∫ ω, ∑' j, mirrorPressure (d / 2) (κ ω j) ∂m + ∫ ω, ∑' j, mixedPressure (d / 4) (κ ω j) ∂m) *
        |x - d| := by
  have hxpos : 0 < x := by linarith [(abs_le.mp hx).1]
  have hdx : Integrable (fun ω => deriv (logDet (κ ω) (R₁ ω) (R₂ ω)) x) m := (h.hasDerivAt hxpos).2
  have hdd : Integrable (fun ω => deriv (logDet (κ ω) (R₁ ω) (R₂ ω)) d) m := (h.hasDerivAt hd).2
  have hmir : Integrable (fun ω => ∑' j, mirrorPressure (d / 2) (κ ω j)) m :=
    h.integrable_mirrorPressure (half_pos hd)
  have hmix : Integrable (fun ω => ∑' j, mixedPressure (d / 4) (κ ω j)) m :=
    h.integrable_mixedPressure (by positivity)
  calc |∫ ω, deriv (logDet (κ ω) (R₁ ω) (R₂ ω)) x ∂m - ∫ ω, deriv (logDet (κ ω) (R₁ ω) (R₂ ω)) d ∂m|
      = |∫ ω, (deriv (logDet (κ ω) (R₁ ω) (R₂ ω)) x - deriv (logDet (κ ω) (R₁ ω) (R₂ ω)) d) ∂m| := by
        rw [← integral_sub hdx hdd]
    _ ≤ ∫ ω, |deriv (logDet (κ ω) (R₁ ω) (R₂ ω)) x - deriv (logDet (κ ω) (R₁ ω) (R₂ ω)) d| ∂m := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm
            (fun ω => deriv (logDet (κ ω) (R₁ ω) (R₂ ω)) x - deriv (logDet (κ ω) (R₁ ω) (R₂ ω)) d)
    _ ≤ ∫ ω, (8 / d * |x - d|) *
          ((∑' j, mirrorPressure (d / 2) (κ ω j)) + ∑' j, mixedPressure (d / 4) (κ ω j)) ∂m := by
        refine integral_mono_ae
          (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using (hdx.sub hdd).norm)
          ((hmir.add hmix).const_mul (8 / d * |x - d|)) ?_
        filter_upwards [h.pos, h.contraction₁, h.contraction₂, h.summable] with ω hpos h₁ h₂ hsum
        have hlip := deriv_logDet_lipschitz h₁ h₂ hpos hsum hd hx
        have hsmir := summable_mirrorPressure hpos hsum (half_pos hd)
        have hsmix := summable_mixedPressure hpos hsum (by positivity : 0 < d / 4)
        rw [hsmir.tsum_add hsmix] at hlip
        exact hlip.trans_eq (by ring)
    _ = 8 / d * (∫ ω, ∑' j, mirrorPressure (d / 2) (κ ω j) ∂m + ∫ ω, ∑' j, mixedPressure (d / 4) (κ ω j) ∂m) *
          |x - d| := by
        rw [integral_const_mul, integral_add hmir hmix]
        ring

end WaveFamily

end CasimirCeiling
