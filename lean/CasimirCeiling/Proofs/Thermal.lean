-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CasimirCeiling.Proofs.Average
public import CasimirCeiling.Proofs.Lattice
public import CasimirCeiling.Proofs.Contraction

/-!
# Sums over the frequencies

The sums over `n` and the integrals over `ξ` and `q` as integrals over one measure, and their convergence.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set

namespace CasimirCeiling

/-- `k_B T ∑_{n ≥ 1} δ(ξ - ξ_n)`, or `ħ/(2π) dξ` on `ξ > 0` if `T = 0`. -/
def Constants.freqMeasure (C : Constants) (T : ℝ) : Measure ℝ :=
  if T = 0 then ENNReal.ofReal (C.hbar / (2 * Real.pi)) • volume.restrict (Ioi 0)
  else ENNReal.ofReal (C.kB * T) • Measure.sum fun n : ℕ => Measure.dirac (C.freq T (n + 1))

/-- `d²q / (2π)²` on the Brillouin zone. -/
def Period.zoneMeasure (L : Period) : Measure Plane :=
  ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ 2) • volume.restrict L.zone

/-- A function of the decay constant that falls fast enough for all sums. -/
def Decays (g : ℝ → ℝ) : Prop := Measurable g ∧ ∃ K x : ℝ, 0 < x ∧ ∀ κ, 0 < κ → |g κ * κ| ≤ K * Real.exp (-(κ * x))

variable (C : Constants) {F : Fluid} {L : Period} {T d : ℝ} {g : ℝ → ℝ}

instance : SFinite (C.freqMeasure T) := by
  unfold Constants.freqMeasure
  split_ifs <;> infer_instance

instance : SFinite L.zoneMeasure := by
  unfold Period.zoneMeasure
  infer_instance

theorem mean_eq (g : Plane → ℝ) : L.mean g = ∫ q, g q ∂L.zoneMeasure := by
  rw [Period.mean, Period.zoneMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

private lemma freq_pos {T : ℝ} (hT : 0 < T) (n : ℕ) : 0 < C.freq T (n + 1) := by
  unfold Constants.freq
  have := C.hbar_pos
  have := C.kB_pos
  positivity

private lemma ae_smul_measure' {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : α → Prop}
    (h : ∀ᵐ x ∂μ, p x) (c : ENNReal) : ∀ᵐ x ∂(c • μ), p x := by
  rw [ae_iff] at h ⊢
  simp [h]

theorem freqMeasure_pos (hT : 0 ≤ T) : ∀ᵐ ξ ∂C.freqMeasure T, 0 < ξ := by
  unfold Constants.freqMeasure
  split_ifs with hT0
  · exact ae_smul_measure' (ae_restrict_mem measurableSet_Ioi) _
  · have hTpos : 0 < T := lt_of_le_of_ne hT (Ne.symm hT0)
    refine ae_smul_measure' ?_ _
    rw [ae_iff]
    have hset : {ξ : ℝ | ¬0 < ξ} = Iic (0 : ℝ) := by ext ξ; simp
    rw [hset]
    simp [Measure.sum_apply, Measure.dirac_apply', measurableSet_Iic, freq_pos C hTpos]

theorem thermalSum_eq (hT : 0 ≤ T) (s₀ : ℝ) {s : ℝ → ℝ} (hs : Integrable s (C.freqMeasure T)) :
    C.thermalSum T s₀ s = (if T = 0 then 0 else C.kB * T * (s₀ / 2)) + ∫ ξ, s ξ ∂C.freqMeasure T := by
  unfold Constants.thermalSum
  unfold Constants.freqMeasure at hs ⊢
  split_ifs at hs ⊢ with hT0
  · rw [zero_add, integral_smul_measure,
      ENNReal.toReal_ofReal (by have := C.hbar_pos; positivity), smul_eq_mul]
  · have hTpos : 0 < T := lt_of_le_of_ne hT (Ne.symm hT0)
    have hkT : 0 < C.kB * T := mul_pos C.kB_pos hTpos
    have hs' : Integrable s (Measure.sum fun n : ℕ => Measure.dirac (C.freq T (n + 1))) :=
      (integrable_smul_measure (ENNReal.ofReal_pos.mpr hkT).ne' ENNReal.ofReal_ne_top).mp hs
    rw [integral_smul_measure, ENNReal.toReal_ofReal hkT.le, smul_eq_mul, integral_sum_measure hs']
    simp_rw [integral_dirac]
    ring

private lemma measurable_decayMin (F : Fluid) : Measurable F.decayMin :=
  Real.continuous_sqrt.measurable.comp (F.measurable_mul.mul (measurable_id.pow_const 2))

private lemma integrableOn_exp_neg_mul_Ioi (a : ℝ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun x => Real.exp (-(x * b))) (Ioi a) := by
  have h := exp_neg_integrableOn_Ioi a hb
  exact h.congr_fun (fun x _ => by congr 1; ring) measurableSet_Ioi

private lemma integral_exp_neg_mul_Ioi (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∫ x in Ioi a, Real.exp (-(x * b)) = Real.exp (-(a * b)) / b := by
  have hderiv : ∀ x ∈ Ici a,
      HasDerivAt (fun t => -Real.exp (-(t * b)) / b) (Real.exp (-(x * b))) x := fun x _ => by
    have h1 : HasDerivAt (fun t => -Real.exp (-(t * b)) / b)
        (-(Real.exp (-(x * b)) * -(1 * b)) / b) x :=
      ((hasDerivAt_id x).mul_const b).neg.exp.neg.div_const b
    exact h1.congr_deriv (by field_simp)
  have hlim : Tendsto (fun t => -Real.exp (-(t * b)) / b) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -(t * b)) atTop atBot :=
      Filter.tendsto_neg_atTop_atBot.comp (Filter.tendsto_id.atTop_mul_const hb)
    have h2 : Tendsto (fun t : ℝ => -Real.exp (-(t * b)) / b) atTop (𝓝 (-0 / b)) :=
      ((Real.tendsto_exp_atBot.comp h1).neg).div_const b
    simpa using h2
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_exp_neg_mul_Ioi a hb) hlim]
  ring

theorem integrable_exp_decayMin (F : Fluid) (hT : 0 ≤ T) {x : ℝ} (hx : 0 < x) :
    Integrable (fun ξ => Real.exp (-(F.decayMin ξ * x))) (C.freqMeasure T) := by
  have hmeas : Measurable fun ξ => Real.exp (-(F.decayMin ξ * x)) :=
    Real.measurable_exp.comp (((measurable_decayMin F).mul_const x).neg)
  obtain ⟨c, hc, ξ₀, hhigh⟩ := F.high
  unfold Constants.freqMeasure
  split_ifs with hT0
  · set M := max ξ₀ 1
    have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hMξ : ξ₀ ≤ M := le_max_left _ _
    haveI : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) M)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    have h1 : IntegrableOn (fun ξ => Real.exp (-(F.decayMin ξ * x))) (Ioc 0 M) := by
      refine (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ξ => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Real.sqrt_nonneg _) hx.le))
    have h2 : IntegrableOn (fun ξ => Real.exp (-(F.decayMin ξ * x))) (Ioi M) := by
      refine (integrableOn_exp_neg_mul_Ioi M (b := √c * x) (by positivity)).mono'
        hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hξ0 : 0 ≤ ξ := le_trans hM0.le hξ.le
      have hdecay : √c * ξ ≤ F.decayMin ξ := by
        calc √c * ξ = √(c * ξ ^ 2) := by rw [Real.sqrt_mul hc.le, Real.sqrt_sq hξ0]
          _ ≤ √(F.ε ξ * F.μ ξ * ξ ^ 2) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (hhigh ξ (le_trans hMξ hξ.le)) (sq_nonneg ξ))
      apply Real.exp_le_exp.mpr
      nlinarith
    have hsub : Ioi (0 : ℝ) ⊆ Ioc 0 M ∪ Ioi M := fun ξ hξ => by
      by_cases h : ξ ≤ M
      · exact Or.inl ⟨hξ, h⟩
      · exact Or.inr (lt_of_not_ge h)
    exact ((h1.union h2).mono_set hsub).smul_measure ENNReal.ofReal_ne_top
  · have hTpos : 0 < T := lt_of_le_of_ne hT (Ne.symm hT0)
    have hα : 0 < 2 * Real.pi * C.kB * T / C.hbar := by
      have := C.hbar_pos
      have := C.kB_pos
      positivity
    set α := 2 * Real.pi * C.kB * T / C.hbar
    have hfreq : ∀ n : ℕ, C.freq T (n + 1) = α * ((n : ℝ) + 1) := fun n => by
      unfold Constants.freq
      push_cast
      ring
    set r := Real.exp (-(√c * x * α))
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
    obtain ⟨N, hN⟩ := exists_nat_gt (ξ₀ / α)
    have hsum : Summable fun n : ℕ => Real.exp (-(F.decayMin (C.freq T (n + 1)) * x)) := by
      rw [← summable_nat_add_iff N]
      refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_)
        ((summable_nat_add_iff N).mpr (summable_geometric_of_lt_one (Real.exp_pos _).le hr1))
      have hm_ge : ξ₀ ≤ C.freq T (n + N + 1) := by
        rw [hfreq (n + N)]
        have h1 : ξ₀ / α < ((n + N : ℕ) : ℝ) + 1 := by
          have hle : (N : ℝ) ≤ ((n + N : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N n
          linarith
        have h2 : ξ₀ < (((n + N : ℕ) : ℝ) + 1) * α := by
          calc ξ₀ = ξ₀ / α * α := (div_mul_cancel₀ ξ₀ hα.ne').symm
            _ < (((n + N : ℕ) : ℝ) + 1) * α := mul_lt_mul_of_pos_right h1 hα
        linarith
      have hfreq_nonneg : 0 ≤ C.freq T (n + N + 1) := (freq_pos C hTpos (n + N)).le
      have hdecay : √c * C.freq T (n + N + 1) ≤ F.decayMin (C.freq T (n + N + 1)) := by
        calc √c * C.freq T (n + N + 1)
            = √(c * C.freq T (n + N + 1) ^ 2) := by
              rw [Real.sqrt_mul hc.le, Real.sqrt_sq hfreq_nonneg]
          _ ≤ √(F.ε (C.freq T (n + N + 1)) * F.μ (C.freq T (n + N + 1)) * C.freq T (n + N + 1) ^ 2) :=
              Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (hhigh _ hm_ge) (sq_nonneg _))
      have hbound : ((n + N : ℕ) : ℝ) * (√c * x * α) ≤ F.decayMin (C.freq T (n + N + 1)) * x := by
        have h1 : α * ((n + N : ℕ) : ℝ) ≤ C.freq T (n + N + 1) := by
          rw [hfreq (n + N)]
          nlinarith
        have h2 : √c * (α * ((n + N : ℕ) : ℝ)) ≤ √c * C.freq T (n + N + 1) :=
          mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg c)
        nlinarith
      calc Real.exp (-(F.decayMin (C.freq T (n + N + 1)) * x))
          ≤ Real.exp (((n + N : ℕ) : ℝ) * -(√c * x * α)) := by
            apply Real.exp_le_exp.mpr
            linarith
        _ = r ^ (n + N) := Real.exp_nat_mul _ (n + N)
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    rw [lintegral_sum_measure]
    simp_rw [lintegral_dirac]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) hsum]
    exact ENNReal.ofReal_lt_top

private lemma mul_exp_neg_le {d κ : ℝ} (hd : 0 < d) (hκ : 0 < κ) :
    κ * Real.exp (-(κ * d)) ≤ 2 / d * Real.exp (-(κ * (d / 2))) := by
  have h1 : κ * (d / 2) ≤ Real.exp (κ * (d / 2)) := by
    linarith [Real.add_one_le_exp (κ * (d / 2))]
  have h2 : 0 ≤ 2 / d * Real.exp (-(κ * d)) := by positivity
  have h3 := mul_le_mul_of_nonneg_right h1 h2
  have hl : κ * (d / 2) * (2 / d * Real.exp (-(κ * d))) = κ * Real.exp (-(κ * d)) := by
    field_simp
  have hr : Real.exp (κ * (d / 2)) * (2 / d * Real.exp (-(κ * d))) =
      2 / d * Real.exp (-(κ * (d / 2))) := by
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  linarith

theorem decays_mirrorEnergy (hd : 0 < d) : Decays (mirrorEnergy d) := by
  refine ⟨Real.measurable_log.comp (measurable_const.sub
    (Real.measurable_exp.comp (((measurable_const.mul measurable_id).mul_const d).neg))),
    (2 * d)⁻¹, d, hd, fun κ hκ => ?_⟩
  obtain ⟨h1, h2⟩ := mirrorEnergy_bounds hd hκ
  have hneg : mirrorEnergy d κ * κ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith [Real.exp_pos (-(2 * κ * d))]) hκ.le
  rw [abs_of_nonpos hneg, ← neg_mul]
  calc -mirrorEnergy d κ * κ ≤ Real.exp (-(κ * d)) / (2 * d) := h2
    _ = (2 * d)⁻¹ * Real.exp (-(κ * d)) := by ring

theorem decays_mixedEnergy (hd : 0 < d) : Decays (mixedEnergy d) := by
  refine ⟨Real.measurable_log.comp (measurable_const.add
    (Real.measurable_exp.comp (((measurable_const.mul measurable_id).mul_const d).neg))),
    2 / d, d / 2, half_pos hd, fun κ hκ => ?_⟩
  obtain ⟨h1, h2⟩ := mixedEnergy_bounds hd hκ
  rw [abs_of_nonneg (mul_nonneg h1 hκ.le)]
  calc mixedEnergy d κ * κ ≤ Real.exp (-(κ * d)) * κ := mul_le_mul_of_nonneg_right h2 hκ.le
    _ = κ * Real.exp (-(κ * d)) := mul_comm _ _
    _ ≤ 2 / d * Real.exp (-(κ * (d / 2))) := mul_exp_neg_le hd hκ

theorem decays_mirrorPressure (hd : 0 < d) : Decays (mirrorPressure d) := by
  refine ⟨(measurable_const.mul measurable_id).div
    ((Real.measurable_exp.comp ((measurable_const.mul measurable_id).mul_const d)).sub measurable_const),
    2 / d ^ 2, d / 2, half_pos hd, fun κ hκ => ?_⟩
  obtain ⟨h1, h2⟩ := mirrorPressure_bounds hd hκ
  rw [abs_of_nonneg (mul_nonneg h1 hκ.le)]
  calc mirrorPressure d κ * κ
      ≤ Real.exp (-(κ * d)) / d * κ := mul_le_mul_of_nonneg_right h2 hκ.le
    _ = κ * Real.exp (-(κ * d)) / d := by ring
    _ ≤ 2 / d * Real.exp (-(κ * (d / 2))) / d :=
      div_le_div_of_nonneg_right (mul_exp_neg_le hd hκ) hd.le
    _ = 2 / d ^ 2 * Real.exp (-(κ * (d / 2))) := by ring

theorem decays_mixedPressure (hd : 0 < d) : Decays (mixedPressure d) := by
  refine ⟨(measurable_const.mul measurable_id).div
    ((Real.measurable_exp.comp ((measurable_const.mul measurable_id).mul_const d)).add measurable_const),
    2 / d ^ 2, d / 2, half_pos hd, fun κ hκ => ?_⟩
  obtain ⟨h1, h2⟩ := mixedPressure_bounds hd hκ
  rw [abs_of_nonneg (mul_nonneg h1 hκ.le)]
  calc mixedPressure d κ * κ
      ≤ Real.exp (-(κ * d)) / d * κ := mul_le_mul_of_nonneg_right h2 hκ.le
    _ = κ * Real.exp (-(κ * d)) / d := by ring
    _ ≤ 2 / d * Real.exp (-(κ * (d / 2))) / d :=
      div_le_div_of_nonneg_right (mul_exp_neg_le hd hκ) hd.le
    _ = 2 / d ^ 2 * Real.exp (-(κ * (d / 2))) := by ring

private lemma fluid_mul_nonneg (F : Fluid) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    0 ≤ F.ε ξ * F.μ ξ * ξ ^ 2 := by
  rcases hξ.eq_or_lt with rfl | hpos
  · simp
  · have := F.ε_pos ξ hpos
    have := F.μ_pos ξ hpos
    positivity

private lemma fluid_mul_pos (F : Fluid) {ξ : ℝ} (hξ : 0 < ξ) :
    0 < F.ε ξ * F.μ ξ * ξ ^ 2 := by
  have := F.ε_pos ξ hξ
  have := F.μ_pos ξ hξ
  positivity

private lemma Decays.integrableOn_mul (hg : Decays g) {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun κ => g κ * κ) (Ioi a) := by
  obtain ⟨hgm, K, x, hx, hK⟩ := hg
  refine ((integrableOn_exp_neg_mul_Ioi a hx).const_mul K).mono'
    (hgm.mul measurable_id).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with κ hκ
  rw [Real.norm_eq_abs]
  exact hK κ (lt_of_le_of_lt ha hκ)

private lemma decays_exp_neg {x : ℝ} (hx : 0 < x) : Decays (fun κ => Real.exp (-(κ * x))) := by
  refine ⟨Real.measurable_exp.comp ((measurable_id.mul_const x).neg),
    2 / x, x / 2, half_pos hx, fun κ hκ => ?_⟩
  rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hκ.le), mul_comm]
  exact mul_exp_neg_le hx hκ

private lemma decay_pos (F : Fluid) (L : Period) {ξ : ℝ} (hξ : 0 < ξ) (q : Plane) (j : L.Wave) :
    0 < L.decay F ξ q j := by
  unfold Period.decay Fluid.decay
  have h1 := fluid_mul_pos F hξ
  exact Real.sqrt_pos.mpr (by positivity)

private lemma summable_abs_of_tsum_ofReal_lt_top {ι : Type*} {f : ι → ℝ}
    (h : ∑' j, ENNReal.ofReal |f j| < ⊤) : Summable fun j => |f j| := by
  refine summable_of_sum_le (fun j => abs_nonneg (f j)) (c := (∑' j, ENNReal.ofReal |f j|).toReal) fun s => ?_
  rw [← ENNReal.toReal_ofReal (Finset.sum_nonneg fun j _ => abs_nonneg (f j))]
  refine ENNReal.toReal_mono h.ne ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun j _ => abs_nonneg (f j)]
  exact ENNReal.sum_le_tsum s

private lemma aestronglyMeasurable_tsum {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {μ : Measure Ω} {f : ι → Ω → ℝ} (hf : ∀ j, Measurable (f j))
    (hs : ∀ᵐ ω ∂μ, Summable fun j => f j ω) :
    AEStronglyMeasurable (fun ω => ∑' j, f j ω) μ := by
  refine aestronglyMeasurable_of_tendsto_ae (f := fun s : Finset ι => fun ω => ∑ j ∈ s, f j ω)
    atTop (fun s => (Finset.measurable_sum s fun j _ => hf j).aestronglyMeasurable) ?_
  filter_upwards [hs] with ω hω
  exact hω.hasSum

private lemma lintegral_tsum_abs_lt_top (F : Fluid) (L : Period) (hg : Decays g) (hT : 0 ≤ T) :
    ∫⁻ p : ℝ × Plane, (∑' j : L.Wave, ENNReal.ofReal |g (L.decay F p.1 p.2 j)|)
      ∂((C.freqMeasure T).prod L.zoneMeasure) < ⊤ := by
  obtain ⟨hgm, K, x, hx, hK⟩ := hg
  set K' := max K 0
  have hK' : 0 ≤ K' := le_max_right K 0
  have hK'le : ∀ κ, 0 < κ → |g κ * κ| ≤ K' * Real.exp (-(κ * x)) := fun κ hκ =>
    (hK κ hκ).trans (mul_le_mul_of_nonneg_right (le_max_left K 0) (Real.exp_pos _).le)
  have hΦ : Measurable fun p : ℝ × Plane => ∑' j : L.Wave, ENNReal.ofReal |g (L.decay F p.1 p.2 j)| :=
    Measurable.ennreal_tsum fun j =>
      ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp hgm).comp (measurable_decay L F j))
  rw [lintegral_prod _ hΦ.aemeasurable]
  set C₀ := (2 * Real.pi)⁻¹ ^ 2 * (4 * Real.pi) * (K' / x)
  have hC₀ : 0 ≤ C₀ := by positivity
  have hle : (fun ξ => ∫⁻ q, (∑' j : L.Wave, ENNReal.ofReal |g (L.decay F ξ q j)|) ∂L.zoneMeasure)
      ≤ᵐ[C.freqMeasure T] fun ξ => ENNReal.ofReal (C₀ * Real.exp (-(F.decayMin ξ * x))) := by
    filter_upwards [freqMeasure_pos C hT] with ξ hξ
    rw [Period.zoneMeasure, lintegral_smul_measure]
    have hzone : ∫⁻ q in L.zone, ∑' j : L.Wave, ENNReal.ofReal |g (L.decay F ξ q j)| =
        ENNReal.ofReal (4 * Real.pi) *
          ∫⁻ κ in Ioi (F.decayMin ξ), ENNReal.ofReal |g κ| * ENNReal.ofReal κ :=
      lintegral_zone L (g := fun κ => ENNReal.ofReal |g κ|)
        (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hgm))
        (fluid_mul_nonneg F hξ.le)
    rw [hzone]
    have hint_le : ∫⁻ κ in Ioi (F.decayMin ξ), ENNReal.ofReal |g κ| * ENNReal.ofReal κ ≤
        ENNReal.ofReal (K' / x * Real.exp (-(F.decayMin ξ * x))) := by
      have hbound : (fun κ => ENNReal.ofReal |g κ| * ENNReal.ofReal κ)
          ≤ᵐ[volume.restrict (Ioi (F.decayMin ξ))] fun κ => ENNReal.ofReal (K' * Real.exp (-(κ * x))) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with κ hκ
        have hκpos : 0 < κ := lt_of_le_of_lt (Real.sqrt_nonneg _) hκ
        have habs : |g κ| * κ = |g κ * κ| := by rw [abs_mul, abs_of_pos hκpos]
        rw [← ENNReal.ofReal_mul (abs_nonneg _), habs]
        exact ENNReal.ofReal_le_ofReal (hK'le κ hκpos)
      calc ∫⁻ κ in Ioi (F.decayMin ξ), ENNReal.ofReal |g κ| * ENNReal.ofReal κ
          ≤ ∫⁻ κ in Ioi (F.decayMin ξ), ENNReal.ofReal (K' * Real.exp (-(κ * x))) :=
            lintegral_mono_ae hbound
        _ = ENNReal.ofReal (∫ κ in Ioi (F.decayMin ξ), K' * Real.exp (-(κ * x))) :=
            (ofReal_integral_eq_lintegral_ofReal
              ((integrableOn_exp_neg_mul_Ioi _ hx).const_mul K')
              (Filter.Eventually.of_forall fun _ => mul_nonneg hK' (Real.exp_pos _).le)).symm
        _ = ENNReal.ofReal (K' / x * Real.exp (-(F.decayMin ξ * x))) := by
            rw [integral_const_mul, integral_exp_neg_mul_Ioi _ hx]
            congr 1
            ring
    calc ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ 2) *
          (ENNReal.ofReal (4 * Real.pi) *
            ∫⁻ κ in Ioi (F.decayMin ξ), ENNReal.ofReal |g κ| * ENNReal.ofReal κ)
        ≤ ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ 2) *
          (ENNReal.ofReal (4 * Real.pi) *
            ENNReal.ofReal (K' / x * Real.exp (-(F.decayMin ξ * x)))) := by
          gcongr
      _ = ENNReal.ofReal (C₀ * Real.exp (-(F.decayMin ξ * x))) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          simp only [C₀]
          ring
  calc ∫⁻ ξ, ∫⁻ q, (∑' j : L.Wave, ENNReal.ofReal |g (L.decay F ξ q j)|) ∂L.zoneMeasure ∂C.freqMeasure T
      ≤ ∫⁻ ξ, ENNReal.ofReal (C₀ * Real.exp (-(F.decayMin ξ * x))) ∂C.freqMeasure T :=
        lintegral_mono_ae hle
    _ < ⊤ := by
        have hint : Integrable (fun ξ => C₀ * Real.exp (-(F.decayMin ξ * x))) (C.freqMeasure T) :=
          (integrable_exp_decayMin C F hT hx).const_mul C₀
        exact (hasFiniteIntegral_iff_ofReal
          (Filter.Eventually.of_forall fun _ => mul_nonneg hC₀ (Real.exp_pos _).le)).mp
          hint.hasFiniteIntegral

theorem integrable_spectral (F : Fluid) (L : Period) (hg : Decays g) (hT : 0 ≤ T) :
    Integrable (fun x : ℝ × Plane => ∑' j, g (L.decay F x.1 x.2 j)) ((C.freqMeasure T).prod L.zoneMeasure) := by
  have hlt := lintegral_tsum_abs_lt_top C F L hg hT
  have hΦ : Measurable fun p : ℝ × Plane => ∑' j : L.Wave, ENNReal.ofReal |g (L.decay F p.1 p.2 j)| :=
    Measurable.ennreal_tsum fun j =>
      ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp hg.1).comp (measurable_decay L F j))
  have hae_abs : ∀ᵐ p ∂((C.freqMeasure T).prod L.zoneMeasure),
      Summable fun j : L.Wave => |g (L.decay F p.1 p.2 j)| :=
    (ae_lt_top hΦ hlt.ne).mono fun _ hp => summable_abs_of_tsum_ofReal_lt_top hp
  have hae_sum : ∀ᵐ p ∂((C.freqMeasure T).prod L.zoneMeasure),
      Summable fun j : L.Wave => g (L.decay F p.1 p.2 j) :=
    hae_abs.mono fun _ hp => Summable.of_norm (by simpa only [Real.norm_eq_abs] using hp)
  refine ⟨aestronglyMeasurable_tsum (fun j => hg.1.comp (measurable_decay L F j)) hae_sum, ?_⟩
  rw [← hasFiniteIntegral_norm_iff,
    hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => norm_nonneg _)]
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hlt
  filter_upwards [hae_abs] with p hp
  have hp_norm : Summable fun j : L.Wave => ‖g (L.decay F p.1 p.2 j)‖ := by
    simpa only [Real.norm_eq_abs] using hp
  have h1 : ‖∑' j : L.Wave, g (L.decay F p.1 p.2 j)‖ ≤ ∑' j : L.Wave, |g (L.decay F p.1 p.2 j)| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hp_norm
  calc ENNReal.ofReal ‖∑' j : L.Wave, g (L.decay F p.1 p.2 j)‖
      ≤ ENNReal.ofReal (∑' j : L.Wave, |g (L.decay F p.1 p.2 j)|) := ENNReal.ofReal_le_ofReal h1
    _ = ∑' j : L.Wave, ENNReal.ofReal |g (L.decay F p.1 p.2 j)| :=
      ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) hp

theorem integrable_spectral_zone (F : Fluid) (L : Period) (hg : Decays g) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    Integrable (fun q : Plane => ∑' j, g (L.decay F ξ q j)) L.zoneMeasure := by
  unfold Period.zoneMeasure
  exact ((integrable_zone L F hg.1 (fluid_mul_nonneg F hξ)
    (hg.integrableOn_mul (Real.sqrt_nonneg _))).1).smul_measure ENNReal.ofReal_ne_top

theorem spectralSum_eq (F : Fluid) (L : Period) (hg : Decays g) (hT : 0 ≤ T) :
    spectralSum C F L T g =
      (if T = 0 then 0 else C.kB * T * ((L.mean fun q => ∑' j, g (L.decay F 0 q j)) / 2)) +
        ∫ x : ℝ × Plane, ∑' j, g (L.decay F x.1 x.2 j) ∂(C.freqMeasure T).prod L.zoneMeasure := by
  have hi := integrable_spectral C F L hg hT
  have hmean : (fun ξ => L.mean fun q => ∑' j, g (L.decay F ξ q j)) =
      fun ξ => ∫ q, ∑' j, g (L.decay F ξ q j) ∂L.zoneMeasure :=
    funext fun ξ => mean_eq _
  rw [spectralSum, hmean, thermalSum_eq C hT _ hi.integral_prod_left, integral_prod _ hi]

/-- The term `n = 0` of the limits is the limit `ξ → 0`. -/
theorem tendsto_mean_spectral (F : Fluid) (L : Period) (hg : Decays g) :
    Tendsto (fun ξ => L.mean fun q => ∑' j, g (L.decay F ξ q j)) (𝓝[>] 0)
      (𝓝 (L.mean fun q => ∑' j, g (L.decay F 0 q j))) := by
  have hgm := hg.1
  obtain ⟨K, x, hx, hK⟩ := hg.2
  set K' := max K 0
  have hK' : 0 ≤ K' := le_max_right K 0
  have h0 : L.mean (fun q => ∑' j, g (L.decay F 0 q j)) =
      Real.pi⁻¹ * ∫ κ in Ioi (0 : ℝ), g κ * κ := by
    have h := mean_spectral L F hgm (fluid_mul_nonneg F le_rfl)
      (hg.integrableOn_mul (Real.sqrt_nonneg _))
    simpa [Fluid.decayMin] using h
  rw [h0]
  have heq : (fun ξ => L.mean fun q => ∑' j, g (L.decay F ξ q j)) =ᶠ[𝓝[>] 0]
      fun ξ => Real.pi⁻¹ * ∫ κ in Ioi (F.decayMin ξ), g κ * κ := by
    filter_upwards [self_mem_nhdsWithin] with ξ hξ
    exact mean_spectral L F hgm (fluid_mul_nonneg F hξ.le)
      (hg.integrableOn_mul (Real.sqrt_nonneg _))
  rw [tendsto_congr' heq]
  apply Tendsto.const_mul
  have hdm : Tendsto F.decayMin (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp F.low
    rw [Real.sqrt_zero] at h
    exact h.congr fun ξ => by simp [Fluid.decayMin]
  have hf0 : IntegrableOn (fun κ => g κ * κ) (Ioi (0 : ℝ)) := hg.integrableOn_mul le_rfl
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun ξ => ?_)
    (by simpa using hdm.const_mul K')
  have ha : 0 ≤ F.decayMin ξ := Real.sqrt_nonneg _
  have hsub1 : Ioc 0 (F.decayMin ξ) ⊆ Ioi (0 : ℝ) := fun κ hκ => hκ.1
  have hsub2 : Ioi (F.decayMin ξ) ⊆ Ioi (0 : ℝ) := fun κ hκ => lt_of_le_of_lt ha hκ
  have hunion : Ioc 0 (F.decayMin ξ) ∪ Ioi (F.decayMin ξ) = Ioi 0 := by
    ext κ
    simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor
    · rintro (⟨h1, _⟩ | h2)
      · exact h1
      · exact lt_of_le_of_lt ha h2
    · intro h1
      by_cases h2 : κ ≤ F.decayMin ξ
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (lt_of_not_ge h2)
  have hdisj : Disjoint (Ioc 0 (F.decayMin ξ)) (Ioi (F.decayMin ξ)) :=
    Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2
  have hsplit : ∫ κ in Ioi (0 : ℝ), g κ * κ =
      (∫ κ in Ioc 0 (F.decayMin ξ), g κ * κ) + ∫ κ in Ioi (F.decayMin ξ), g κ * κ := by
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioi (hf0.mono_set hsub1) (hf0.mono_set hsub2)]
  have hdiff : (∫ κ in Ioi (F.decayMin ξ), g κ * κ) - (∫ κ in Ioi (0 : ℝ), g κ * κ) =
      -(∫ κ in Ioc 0 (F.decayMin ξ), g κ * κ) := by linarith
  rw [hdiff, norm_neg]
  haveI : IsFiniteMeasure (volume.restrict (Ioc 0 (F.decayMin ξ))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  calc ‖∫ κ in Ioc 0 (F.decayMin ξ), g κ * κ‖
      ≤ ∫ κ in Ioc 0 (F.decayMin ξ), ‖g κ * κ‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ in Ioc 0 (F.decayMin ξ), K' := by
        refine integral_mono_ae (hf0.mono_set hsub1).norm (integrable_const K') ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with κ hκ
        rw [Real.norm_eq_abs]
        have hexp : Real.exp (-(κ * x)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hκ.1.le hx.le))
        calc |g κ * κ| ≤ K * Real.exp (-(κ * x)) := hK κ hκ.1
          _ ≤ K' * Real.exp (-(κ * x)) :=
            mul_le_mul_of_nonneg_right (le_max_left K 0) (Real.exp_pos _).le
          _ ≤ K' * 1 := mul_le_mul_of_nonneg_left hexp hK'
          _ = K' := mul_one K'
    _ = K' * F.decayMin ξ := by
        rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr ha), sub_zero, smul_eq_mul, mul_comm]

/-- The waves at all frequencies `ξ_n`, `n ≥ 1`, or at all `ξ > 0` if `T = 0`. -/
theorem waveFamily (B₁ B₂ : Body F L) (hT : 0 ≤ T) :
    WaveFamily ((C.freqMeasure T).prod L.zoneMeasure) (fun x => L.decay F x.1 x.2) (fun x => B₁.refl x.1 x.2)
      fun x => B₂.refl x.1 x.2 := by
  have hpos_fst : ∀ᵐ x ∂((C.freqMeasure T).prod L.zoneMeasure), 0 < x.1 :=
    Measure.quasiMeasurePreserving_fst.ae (freqMeasure_pos C hT)
  refine ⟨fun j => measurable_decay L F j, B₁.measurable_entry, B₂.measurable_entry,
    hpos_fst.mono fun x hx j => decay_pos F L hx x.2 j,
    hpos_fst.mono fun x hx => isContraction_refl B₁ hx x.2,
    hpos_fst.mono fun x hx => isContraction_refl B₂ hx x.2,
    ?_, fun x hx => integrable_spectral C F L (decays_mirrorEnergy hx) hT⟩
  have hsum_nat : ∀ n : ℕ, ∀ᵐ p ∂((C.freqMeasure T).prod L.zoneMeasure),
      Summable fun j : L.Wave => Real.exp (-(L.decay F p.1 p.2 j * (1 / ((n : ℝ) + 1)))) := by
    intro n
    have hxn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hlt := lintegral_tsum_abs_lt_top C F L (decays_exp_neg hxn) hT
    have hΦ : Measurable fun p : ℝ × Plane =>
        ∑' j : L.Wave, ENNReal.ofReal |Real.exp (-(L.decay F p.1 p.2 j * (1 / ((n : ℝ) + 1))))| :=
      Measurable.ennreal_tsum fun j =>
        ENNReal.measurable_ofReal.comp
          ((continuous_abs.measurable.comp (decays_exp_neg hxn).1).comp (measurable_decay L F j))
    filter_upwards [ae_lt_top hΦ hlt.ne] with p hp
    have h := summable_abs_of_tsum_ofReal_lt_top hp
    simpa only [abs_of_pos (Real.exp_pos _)] using h
  filter_upwards [ae_all_iff.mpr hsum_nat, hpos_fst] with p hp hξ x hx
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun j => ?_) (hp n)
  apply Real.exp_le_exp.mpr
  have hκ : 0 < L.decay F p.1 p.2 j := decay_pos F L hξ p.2 j
  nlinarith

private lemma measurable_prodMk_plane (ξ : ℝ) : Measurable fun q : Plane => (ξ, q) :=
  measurable_const.prodMk measurable_id

private lemma measurable_decay_zone (F : Fluid) (L : Period) (ξ : ℝ) (j : L.Wave) :
    Measurable fun q : Plane => L.decay F ξ q j := by
  have h : Measurable (Function.uncurry fun (x : ℝ) (q : Plane) => L.decay F x q j) := measurable_decay L F j
  exact h.of_uncurry_left

private lemma measurable_entry_zone (B : Body F L) (ξ : ℝ) (i j : L.Wave) :
    Measurable fun q : Plane => entry (B.refl ξ q) i j :=
  (B.measurable_entry i j).comp (measurable_prodMk_plane ξ)

private lemma summable_exp_zone_nat (F : Fluid) (L : Period) {ξ : ℝ} (hξ : 0 < ξ) (n : ℕ) :
    ∀ᵐ q ∂L.zoneMeasure, Summable fun j : L.Wave => Real.exp (-(L.decay F ξ q j * (1 / ((n : ℝ) + 1)))) := by
  have hxn : (0 : ℝ) < 1 / ((n : ℝ) + 1) :=
    one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)
  have hgn := decays_exp_neg hxn
  have h := (integrable_zone L F hgn.1 (fluid_mul_nonneg F hξ.le)
    (hgn.integrableOn_mul (Real.sqrt_nonneg (F.ε ξ * F.μ ξ * ξ ^ 2)))).2
  unfold Period.zoneMeasure
  exact ae_smul_measure' h _

private lemma summable_exp_zone (F : Fluid) (L : Period) {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᵐ q ∂L.zoneMeasure, ∀ x : ℝ, 0 < x → Summable fun j : L.Wave => Real.exp (-(L.decay F ξ q j * x)) := by
  refine (ae_all_iff.mpr (summable_exp_zone_nat F L hξ)).mono fun q hq x hx => ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun j => ?_) (hq n)
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hn.le (decay_pos F L hξ q j).le))

/-- The waves at one frequency. -/
theorem waveFamily_zone (B₁ B₂ : Body F L) {ξ : ℝ} (hξ : 0 < ξ) :
    WaveFamily L.zoneMeasure (L.decay F ξ) (B₁.refl ξ) (B₂.refl ξ) :=
  ⟨measurable_decay_zone F L ξ,
    measurable_entry_zone B₁ ξ,
    measurable_entry_zone B₂ ξ,
    Filter.Eventually.of_forall fun q j => decay_pos F L hξ q j,
    Filter.Eventually.of_forall fun q => isContraction_refl B₁ hξ q,
    Filter.Eventually.of_forall fun q => isContraction_refl B₂ hξ q,
    summable_exp_zone F L hξ,
    fun _ hx => integrable_spectral_zone F L (decays_mirrorEnergy hx) hξ.le⟩

theorem freeEnergy_eq (B₁ B₂ : Body F L) (hT : 0 ≤ T) (hd : 0 < d) :
    freeEnergy C B₁ B₂ T d = (if T = 0 then 0 else C.kB * T * (staticLogDet B₁ B₂ d / 2)) +
      ∫ x : ℝ × Plane, logDet (L.decay F x.1 x.2) (B₁.refl x.1 x.2) (B₂.refl x.1 x.2) d
        ∂(C.freqMeasure T).prod L.zoneMeasure := by
  have hi := (waveFamily C B₁ B₂ hT).integrable_logDet hd
  have hzone : zoneLogDet B₁ B₂ d =
      fun ξ => ∫ q, logDet (L.decay F ξ q) (B₁.refl ξ q) (B₂.refl ξ q) d ∂L.zoneMeasure :=
    funext fun ξ => mean_eq _
  rw [freeEnergy, hzone, thermalSum_eq C hT _ hi.integral_prod_left, integral_prod _ hi]

end CasimirCeiling
