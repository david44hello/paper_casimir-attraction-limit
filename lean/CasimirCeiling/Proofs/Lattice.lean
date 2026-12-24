-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CasimirCeiling.Defs.Main

/-!
# The Brillouin zone and the lattice make up the whole plane

`∫_B d²q/(2π)² ∑_j g(κ_j) = (1/π) ∫_{κ₀}^∞ g(κ) κ dκ`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set

namespace CasimirCeiling

variable (L : Period) (F : Fluid)

instance (L : Period) : Countable L.recip := by
  have hmem : ∀ c : Fin 2 → ℤ,
      (∑ i : Fin 2, c i • L.basis i) ∈ Submodule.span ℤ (Set.range L.basis) :=
    fun c => Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ (c i) (Submodule.subset_span ⟨i, rfl⟩)
  let f : (Fin 2 → ℤ) → L.recip := fun c => ⟨∑ i : Fin 2, c i • L.basis i, hmem c⟩
  have hf : Function.Surjective f := by
    rintro ⟨x, hx⟩
    suffices ∃ c : Fin 2 → ℤ, ∑ i : Fin 2, c i • L.basis i = x by
      rcases this with ⟨c, hc⟩
      exact ⟨c, Subtype.ext hc⟩
    refine Submodule.span_induction
      (p := fun y _ => ∃ c : Fin 2 → ℤ, ∑ i : Fin 2, c i • L.basis i = y) ?_ ?_ ?_ ?_ hx
    · rintro y ⟨j, rfl⟩
      refine ⟨fun i => if i = j then 1 else 0, ?_⟩
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [hij]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    · exact ⟨0, by simp⟩
    · rintro x y _ _ ⟨cx, hx⟩ ⟨cy, hy⟩
      exact ⟨fun i => cx i + cy i, by simp [add_smul, Finset.sum_add_distrib, hx, hy]⟩
    · rintro a x _ ⟨cx, hx⟩
      exact ⟨fun i => a * cx i, by simp [mul_smul, ← Finset.smul_sum, hx]⟩
  exact hf.countable

private lemma measurableEmbedding_plane_add_left (g : Plane) :
    MeasurableEmbedding (g + ·) :=
  ⟨fun _ _ h => add_left_cancel h, (continuous_const.add continuous_id).measurable,
    fun s hs => by
      have himg : (g + ·) '' s = (-g + ·) ⁻¹' s := by
        ext x
        simp only [mem_image, mem_preimage]
        constructor
        · rintro ⟨y, hy, rfl⟩
          simpa using hy
        · intro hx
          exact ⟨-g + x, hx, by simp⟩
      rw [himg]
      exact (continuous_const.add continuous_id).measurable hs⟩

open scoped Pointwise in
private theorem lintegral_zone_unfold {f : Plane → ENNReal} (hf : Measurable f) :
    ∫⁻ q in L.zone, ∑' G : L.recip, f (q + (G : Plane)) = ∫⁻ k : Plane, f k := by
  haveI : VAddInvariantMeasure L.recip Plane volume := by
    constructor
    intro c s hs
    change volume (((c : Plane) + ·) ⁻¹' s) = volume s
    rw [← Measure.map_apply (measurableEmbedding_plane_add_left (c : Plane)).measurable hs,
      (measurePreserving_add_left (volume : Measure Plane) (c : Plane)).map_eq]
  have hmeas : ∀ G : L.recip,
      AEMeasurable (fun q : Plane => f (q + (G : Plane))) (volume.restrict L.zone) := fun G =>
    (hf.comp (measurable_id.add
      (measurable_const : Measurable fun _ : Plane => (G : Plane)))).aemeasurable
  rw [lintegral_tsum hmeas]
  rw [L.isFundamental.lintegral_eq_tsum f]
  refine tsum_congr fun G => ?_
  have hpre : ((G : Plane) + ·) ⁻¹' (G +ᵥ L.zone) = L.zone := by
    ext q
    simp only [mem_preimage, mem_vadd_set]
    constructor
    · rintro ⟨z, hz, hzq⟩
      have hzq' : (G : Plane) + z = (G : Plane) + q := hzq
      rwa [← add_left_cancel hzq']
    · intro hq
      exact ⟨q, hq, rfl⟩
  have hmp :=
    (measurePreserving_add_left (volume : Measure Plane) (G : Plane)).setLIntegral_comp_preimage_emb
      (measurableEmbedding_plane_add_left (G : Plane)) f (G +ᵥ L.zone)
  rw [hpre] at hmp
  rw [← hmp]
  exact lintegral_congr fun q => congrArg f (add_comm q (G : Plane))

private theorem lintegral_plane_radial {h : ℝ → ENNReal} (hh : Measurable h) :
    ∫⁻ k : Plane, h ‖k‖ =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ r in Ioi (0 : ℝ), h r * ENNReal.ofReal r := by
  let μ : Measure ℝ := Measure.map (fun k : Plane => ‖k‖) volume
  let ν : Measure ℝ :=
    (volume.restrict (Ioi (0 : ℝ))).withDensity (fun r => ENNReal.ofReal (2 * Real.pi * r))
  have hμ_Iio : ∀ R : ℝ, μ (Iio R) = if R ≤ 0 then 0 else ENNReal.ofReal (Real.pi * R ^ 2) := by
    intro R
    change Measure.map (fun k : Plane => ‖k‖) volume (Iio R) = _
    rw [Measure.map_apply continuous_norm.measurable measurableSet_Iio]
    split_ifs with hR
    · have hemp : (fun k : Plane => ‖k‖) ⁻¹' Iio R = ∅ := by
        ext k
        simp only [mem_preimage, mem_Iio, mem_empty_iff_false, iff_false, not_lt]
        exact hR.trans (norm_nonneg k)
      rw [hemp, measure_empty]
    · push_neg at hR
      have hball : (fun k : Plane => ‖k‖) ⁻¹' Iio R = Metric.ball (0 : Plane) R := by
        ext k
        simp [Metric.mem_ball, dist_zero_right]
      rw [hball, EuclideanSpace.volume_ball]
      have hdiv : (2 : ℝ) / 2 = 1 := by norm_num
      simp only [Fintype.card_fin, Nat.cast_ofNat, hdiv, Real.rpow_one, ENNReal.rpow_one,
        div_one, ENNReal.ofReal_one, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
        Real.sq_sqrt Real.pi_pos.le]
      rw [← ENNReal.ofReal_pow hR.le, ← ENNReal.ofReal_mul (sq_nonneg R), mul_comm]
      have hG : Real.Gamma ((1 : ℝ) + 1) = 1 := by
        rw [show (1 : ℝ) + 1 = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
        norm_num
      rw [hG, div_one]
  have hν_Iio : ∀ R : ℝ, ν (Iio R) = if R ≤ 0 then 0 else ENNReal.ofReal (Real.pi * R ^ 2) := by
    intro R
    change (volume.restrict (Ioi (0 : ℝ))).withDensity
      (fun r => ENNReal.ofReal (2 * Real.pi * r)) (Iio R) = _
    rw [withDensity_apply, Measure.restrict_restrict measurableSet_Iio]
    · split_ifs with hR
      · have hemp : Iio R ∩ Ioi (0 : ℝ) = ∅ := by
          ext r
          simp only [mem_inter_iff, mem_Iio, mem_Ioi, mem_empty_iff_false, iff_false, not_and]
          intro hr1 hr2
          linarith
        rw [hemp, Measure.restrict_empty, lintegral_zero_measure]
      · push_neg at hR
        have hioo : Iio R ∩ Ioi (0 : ℝ) = Ioo 0 R := by
          ext r
          simp only [mem_inter_iff, mem_Iio, mem_Ioi, mem_Ioo, and_comm]
        rw [hioo]
        have hint : IntegrableOn (fun r : ℝ => 2 * Real.pi * r) (Ioo 0 R) :=
          ((continuous_const.mul continuous_id).continuousOn.integrableOn_Icc).mono_set
            Ioo_subset_Icc_self
        have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) R)] fun r => 2 * Real.pi * r :=
          ae_restrict_of_forall_mem measurableSet_Ioo fun r hr =>
            mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) hr.1.le
        rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
        congr 1
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hR.le]
        have hd : ∀ r ∈ uIcc (0 : ℝ) R,
            HasDerivAt (fun x : ℝ => Real.pi * x ^ 2) (2 * Real.pi * r) r := by
          intro r _
          convert (hasDerivAt_pow 2 r).const_mul Real.pi using 1
          ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((continuous_const.mul continuous_id).intervalIntegrable 0 R)]
        ring
    · exact measurableSet_Iio
  have hμν_Iio : ∀ R : ℝ, μ (Iio R) = ν (Iio R) := fun R => by rw [hμ_Iio, hν_Iio]
  have hμ_lt : ∀ R : ℝ, μ (Iio R) < ⊤ := fun R => by
    rw [hμ_Iio]
    split_ifs
    · exact ENNReal.zero_lt_top
    · exact ENNReal.ofReal_lt_top
  haveI : IsLocallyFiniteMeasure μ :=
    ⟨fun x => ⟨Iio (x + 1), Iio_mem_nhds (lt_add_one x), hμ_lt (x + 1)⟩⟩
  haveI : IsLocallyFiniteMeasure ν :=
    ⟨fun x => ⟨Iio (x + 1), Iio_mem_nhds (lt_add_one x), by rw [← hμν_Iio]; exact hμ_lt (x + 1)⟩⟩
  have hμν : μ = ν := by
    apply Measure.ext_of_Ico
    intro a b hab
    have hset : Ico a b = Iio b \ Iio a := by
      ext x
      simp only [mem_Ico, mem_diff, mem_Iio, not_lt, and_comm]
    rw [hset, measure_diff (Iio_subset_Iio hab.le) measurableSet_Iio.nullMeasurableSet (hμ_lt a).ne,
      measure_diff (Iio_subset_Iio hab.le) measurableSet_Iio.nullMeasurableSet
        (by rw [← hμν_Iio]; exact (hμ_lt a).ne), hμν_Iio, hμν_Iio]
  calc ∫⁻ k : Plane, h ‖k‖
      = ∫⁻ r, h r ∂μ := (lintegral_map hh continuous_norm.measurable).symm
    _ = ∫⁻ r, h r ∂ν := by rw [hμν]
    _ = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (2 * Real.pi * r) * h r := by
        change ∫⁻ r, h r ∂((volume.restrict (Ioi (0 : ℝ))).withDensity
          (fun r => ENNReal.ofReal (2 * Real.pi * r))) = _
        rw [lintegral_withDensity_eq_lintegral_mul]
        · rfl
        · exact ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_id)
        · exact hh
    _ = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (2 * Real.pi) * (h r * ENNReal.ofReal r) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
        rw [ENNReal.ofReal_mul (mul_nonneg zero_le_two Real.pi_pos.le), mul_assoc,
          mul_comm (ENNReal.ofReal r)]
    _ = ENNReal.ofReal (2 * Real.pi) * ∫⁻ r in Ioi (0 : ℝ), h r * ENNReal.ofReal r :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

private theorem lintegral_radial_subst {g : ℝ → ENNReal} {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ r in Ioi (0 : ℝ), g (√(r ^ 2 + c)) * ENNReal.ofReal r =
      ∫⁻ κ in Ioi (√c), g κ * ENNReal.ofReal κ := by
  let f : ℝ → ℝ := fun r => √(r ^ 2 + c)
  let f' : ℝ → ℝ := fun r => r / √(r ^ 2 + c)
  have hf' : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt f (f' r) (Ioi 0) r := by
    intro r hr
    have hpos : 0 < r ^ 2 + c := add_pos_of_pos_of_nonneg (sq_pos_of_pos hr) hc
    have hd1 : HasDerivAt (fun x : ℝ => x ^ 2 + c) (2 * r) r := by
      convert (hasDerivAt_pow 2 r).add_const c using 1
      ring
    have hd2 : HasDerivAt f (f' r) r := by
      convert hd1.sqrt hpos.ne' using 1
      dsimp [f']
      exact (mul_div_mul_left r (√(r ^ 2 + c)) two_ne_zero).symm
    exact hd2.hasDerivWithinAt
  have hf : InjOn f (Ioi 0) := by
    intro r₁ hr₁ r₂ hr₂ heq
    have hsq : (√(r₁ ^ 2 + c)) ^ 2 = (√(r₂ ^ 2 + c)) ^ 2 := congrArg (· ^ 2) heq
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
    have h1 : 0 < r₁ := hr₁
    have h2 : 0 < r₂ := hr₂
    nlinarith
  have himg : f '' Ioi (0 : ℝ) = Ioi (√c) := by
    ext κ
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact Real.sqrt_lt_sqrt hc (lt_add_of_pos_left c (sq_pos_of_pos hr))
    · intro hκ
      have hκ0 : 0 < κ := lt_of_le_of_lt (Real.sqrt_nonneg c) hκ
      have hc_lt : c < κ ^ 2 := by
        have h1 : (√c) ^ 2 < κ ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg c]) hκ
        rwa [Real.sq_sqrt hc] at h1
      refine ⟨√(κ ^ 2 - c), Real.sqrt_pos.mpr (sub_pos.mpr hc_lt), ?_⟩
      dsimp [f]
      rw [Real.sq_sqrt (sub_nonneg.mpr hc_lt.le), sub_add_cancel, Real.sqrt_sq hκ0.le]
  have hchg := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hf' hf
    (fun κ => g κ * ENNReal.ofReal κ)
  rw [himg] at hchg
  rw [hchg]
  refine (setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_).symm
  have hr0 : 0 < r := hr
  have hpos : 0 < r ^ 2 + c := add_pos_of_pos_of_nonneg (sq_pos_of_pos hr0) hc
  have hspos : 0 < √(r ^ 2 + c) := Real.sqrt_pos.mpr hpos
  dsimp only [f, f']
  rw [abs_of_nonneg (div_nonneg hr0.le hspos.le), mul_left_comm,
    ← ENNReal.ofReal_mul (div_nonneg hr0.le hspos.le), div_mul_cancel₀ r hspos.ne']

/-- Unfolding the lattice, in polar coordinates, with `κ² = k² + c`. -/
theorem lintegral_zone {g : ℝ → ENNReal} (hg : Measurable g) {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ q in L.zone, ∑' j : L.Wave, g (√(‖q + (j.1 : Plane)‖ ^ 2 + c)) =
      ENNReal.ofReal (4 * Real.pi) * ∫⁻ κ in Ioi (√c), g κ * ENNReal.ofReal κ := by
  have hpol : ∀ q : Plane,
      ∑' j : L.Wave, g (√(‖q + (j.1 : Plane)‖ ^ 2 + c)) =
        2 * ∑' G : L.recip, g (√(‖q + (G : Plane)‖ ^ 2 + c)) := by
    intro q
    rw [ENNReal.tsum_prod']
    have hcard : Fintype.card Pol = 2 := by
      change ({Pol.TE, Pol.TM} : Finset Pol).card = 2
      exact Finset.card_pair (by intro h; cases h)
    have htwo : ∀ G : L.recip,
        (∑' _ : Pol, g (√(‖q + (G : Plane)‖ ^ 2 + c))) =
          2 * g (√(‖q + (G : Plane)‖ ^ 2 + c)) := by
      intro G
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_ofNat]
    simp_rw [htwo, ENNReal.tsum_mul_left]
  simp_rw [hpol]
  rw [lintegral_const_mul' 2 _ (by simp)]
  have hf : Measurable fun k : Plane => g (√(‖k‖ ^ 2 + c)) :=
    hg.comp (Real.continuous_sqrt.measurable.comp
      ((continuous_norm.measurable.pow_const 2).add measurable_const))
  rw [lintegral_zone_unfold L hf]
  have hh : Measurable fun r : ℝ => g (√(r ^ 2 + c)) :=
    hg.comp (Real.continuous_sqrt.measurable.comp
      ((measurable_id.pow_const 2).add measurable_const))
  rw [lintegral_plane_radial hh, lintegral_radial_subst hc, ← mul_assoc]
  congr 1
  rw [show (2 : ENNReal) = ENNReal.ofReal 2 by simp,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  ring

theorem measurable_decay (j : L.Wave) : Measurable fun x : ℝ × Plane => L.decay F x.1 x.2 j := by
  unfold Period.decay Fluid.decay
  refine Real.continuous_sqrt.measurable.comp ?_
  refine ((continuous_norm.measurable.comp (measurable_snd.add measurable_const)).pow_const 2).add ?_
  exact (F.measurable_mul.comp measurable_fst).mul (measurable_fst.pow_const 2)

private theorem integrable_zone_aux {g : ℝ → ℝ} (hg : Measurable g) {ξ : ℝ}
    (hξ : 0 ≤ F.ε ξ * F.μ ξ * ξ ^ 2)
    (hi : IntegrableOn (fun κ => g κ * κ) (Ioi (F.decayMin ξ))) :
    IntegrableOn (fun q => ∑' j, g (L.decay F ξ q j)) L.zone ∧
      ∀ᵐ q ∂(volume.restrict L.zone), Summable fun j => g (L.decay F ξ q j) := by
  have hdec : ∀ j : L.Wave, Measurable fun q : Plane => L.decay F ξ q j := fun j => by
    unfold Period.decay Fluid.decay
    refine Real.continuous_sqrt.measurable.comp ?_
    refine ((continuous_norm.measurable.comp ?_).pow_const 2).add measurable_const
    exact measurable_id.add measurable_const
  have hlin : ∫⁻ q in L.zone, ∑' j : L.Wave, ‖g (L.decay F ξ q j)‖ₑ =
      ENNReal.ofReal (4 * Real.pi) *
        ∫⁻ κ in Ioi (F.decayMin ξ), ‖g κ‖ₑ * ENNReal.ofReal κ :=
    lintegral_zone L (continuous_enorm.measurable.comp hg) hξ
  have hlt : ∫⁻ q in L.zone, ∑' j : L.Wave, ‖g (L.decay F ξ q j)‖ₑ < ⊤ := by
    rw [hlin]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    have heq : ∫⁻ κ in Ioi (F.decayMin ξ), ‖g κ‖ₑ * ENNReal.ofReal κ =
        ∫⁻ κ in Ioi (F.decayMin ξ), ‖g κ * κ‖ₑ := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun κ hκ => ?_
      have hκ0 : 0 ≤ κ := le_trans (Real.sqrt_nonneg _) (le_of_lt hκ)
      rw [enorm_mul]
      congr 1
      rw [← ofReal_norm_eq_enorm, Real.norm_of_nonneg hκ0]
    rw [heq]
    exact hi.2
  have hae_lt : ∀ᵐ q ∂(volume.restrict L.zone),
      (∑' j : L.Wave, ‖g (L.decay F ξ q j)‖ₑ) < ⊤ :=
    ae_lt_top (Measurable.ennreal_tsum fun j =>
      (continuous_enorm.measurable.comp hg).comp (hdec j)) hlt.ne
  have hae_summ_norm : ∀ᵐ q ∂(volume.restrict L.zone),
      Summable fun j : L.Wave => ‖g (L.decay F ξ q j)‖ := by
    filter_upwards [hae_lt] with q hq
    have hnn : Summable fun j : L.Wave => ‖g (L.decay F ξ q j)‖₊ :=
      ENNReal.tsum_coe_ne_top_iff_summable.mp (by simpa [enorm_eq_nnnorm] using hq.ne)
    exact NNReal.summable_coe.mpr hnn
  have hae_summ : ∀ᵐ q ∂(volume.restrict L.zone),
      Summable fun j : L.Wave => g (L.decay F ξ q j) := by
    filter_upwards [hae_summ_norm] with q hq
    exact Summable.of_norm hq
  refine ⟨⟨?_, ?_⟩, hae_summ⟩
  · refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset L.Wave))
      (fun s => Finset.aestronglyMeasurable_sum s fun j _ =>
        (hg.comp (hdec j)).aestronglyMeasurable) ?_
    filter_upwards [hae_summ] with q hq
    simp_rw [Finset.sum_apply, Function.comp_apply]
    exact hq.hasSum
  · refine lt_of_le_of_lt ?_ hlt
    refine lintegral_mono_ae ?_
    filter_upwards [hae_summ_norm] with q hq
    have hle : ‖∑' j : L.Wave, g (L.decay F ξ q j)‖ ≤ ∑' j : L.Wave, ‖g (L.decay F ξ q j)‖ :=
      norm_tsum_le_tsum_norm hq
    calc ‖∑' j : L.Wave, g (L.decay F ξ q j)‖ₑ
        = ENNReal.ofReal ‖∑' j : L.Wave, g (L.decay F ξ q j)‖ := by rw [ofReal_norm_eq_enorm]
      _ ≤ ENNReal.ofReal (∑' j : L.Wave, ‖g (L.decay F ξ q j)‖) := ENNReal.ofReal_le_ofReal hle
      _ = ∑' j : L.Wave, ENNReal.ofReal ‖g (L.decay F ξ q j)‖ :=
          ENNReal.ofReal_tsum_of_nonneg (fun j => norm_nonneg _) hq
      _ = ∑' j : L.Wave, ‖g (L.decay F ξ q j)‖ₑ := by simp_rw [ofReal_norm_eq_enorm]

private theorem mean_spectral_nonneg {g : ℝ → ℝ} (hg : Measurable g) (hgnn : ∀ κ, 0 ≤ g κ)
    {ξ : ℝ} (hξ : 0 ≤ F.ε ξ * F.μ ξ * ξ ^ 2)
    (hi : IntegrableOn (fun κ => g κ * κ) (Ioi (F.decayMin ξ))) :
    L.mean (fun q => ∑' j, g (L.decay F ξ q j)) =
      Real.pi⁻¹ * ∫ κ in Ioi (F.decayMin ξ), g κ * κ := by
  have ⟨hint, hsumm⟩ := integrable_zone_aux L F hg hξ hi
  unfold Period.mean
  have hnn_zone : 0 ≤ᵐ[volume.restrict L.zone] fun q => ∑' j, g (L.decay F ξ q j) :=
    ae_of_all _ fun q => tsum_nonneg fun j => hgnn _
  rw [integral_eq_lintegral_of_nonneg_ae hnn_zone hint.aestronglyMeasurable]
  have hlin_eq : ∫⁻ q in L.zone, ENNReal.ofReal (∑' j, g (L.decay F ξ q j)) =
      ∫⁻ q in L.zone, ∑' j, ENNReal.ofReal (g (L.decay F ξ q j)) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hsumm] with q hq
    exact ENNReal.ofReal_tsum_of_nonneg (fun j => hgnn _) hq
  have hzone : ∫⁻ q in L.zone, ∑' j, ENNReal.ofReal (g (L.decay F ξ q j)) =
      ENNReal.ofReal (4 * Real.pi) *
        ∫⁻ κ in Ioi (F.decayMin ξ), ENNReal.ofReal (g κ) * ENNReal.ofReal κ :=
    lintegral_zone L (ENNReal.measurable_ofReal.comp hg) hξ
  rw [hlin_eq, hzone]
  have hprod : ∫⁻ κ in Ioi (F.decayMin ξ), ENNReal.ofReal (g κ) * ENNReal.ofReal κ =
      ∫⁻ κ in Ioi (F.decayMin ξ), ENNReal.ofReal (g κ * κ) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun κ _ => ?_
    exact (ENNReal.ofReal_mul (hgnn κ)).symm
  rw [hprod, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have hnn_ioi : 0 ≤ᵐ[volume.restrict (Ioi (F.decayMin ξ))] fun κ => g κ * κ :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun κ hκ =>
      mul_nonneg (hgnn κ) (le_trans (Real.sqrt_nonneg _) (le_of_lt hκ))
  rw [← integral_eq_lintegral_of_nonneg_ae hnn_ioi hi.aestronglyMeasurable]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- The outer members of equation (2.2) of the paper, for measurable `g` with `g(κ) κ` integrable above `κ₀`, and
`ε μ ξ² ≥ 0`. -/
theorem mean_spectral {g : ℝ → ℝ} (hg : Measurable g) {ξ : ℝ} (hξ : 0 ≤ F.ε ξ * F.μ ξ * ξ ^ 2)
    (hi : IntegrableOn (fun κ => g κ * κ) (Ioi (F.decayMin ξ))) :
    L.mean (fun q => ∑' j, g (L.decay F ξ q j)) = Real.pi⁻¹ * ∫ κ in Ioi (F.decayMin ξ), g κ * κ := by
  let gpos : ℝ → ℝ := fun κ => max (g κ) 0
  let gneg : ℝ → ℝ := fun κ => max (-g κ) 0
  have hg_eq : ∀ κ, g κ = gpos κ - gneg κ := by
    intro κ
    dsimp [gpos, gneg]
    rcases le_total (g κ) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
  have hgpos : Measurable gpos := hg.max measurable_const
  have hgneg : Measurable gneg := hg.neg.max measurable_const
  have hnnpos : ∀ κ, 0 ≤ gpos κ := fun κ => le_max_right _ _
  have hnnneg : ∀ κ, 0 ≤ gneg κ := fun κ => le_max_right _ _
  have hipos : IntegrableOn (fun κ => gpos κ * κ) (Ioi (F.decayMin ξ)) := by
    refine hi.norm.mono' (hgpos.mul measurable_id).aestronglyMeasurable (ae_of_all _ fun κ => ?_)
    rw [norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg κ)
    dsimp [gpos]
    rcases le_total (g κ) 0 with h | h
    · rw [max_eq_right h, abs_zero]; exact abs_nonneg _
    · rw [max_eq_left h]
  have hineg : IntegrableOn (fun κ => gneg κ * κ) (Ioi (F.decayMin ξ)) := by
    refine hi.norm.mono' (hgneg.mul measurable_id).aestronglyMeasurable (ae_of_all _ fun κ => ?_)
    rw [norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg κ)
    dsimp [gneg]
    rcases le_total (g κ) 0 with h | h
    · rw [max_eq_left (neg_nonneg.mpr h), abs_neg]
    · rw [max_eq_right (neg_nonpos.mpr h), abs_zero]; exact abs_nonneg _
  have ⟨hintpos, hsumpos⟩ := integrable_zone_aux L F hgpos hξ hipos
  have ⟨hintneg, hsumneg⟩ := integrable_zone_aux L F hgneg hξ hineg
  have hmean_pos := mean_spectral_nonneg L F hgpos hnnpos hξ hipos
  have hmean_neg := mean_spectral_nonneg L F hgneg hnnneg hξ hineg
  have htsum_ae : (fun q => ∑' j, g (L.decay F ξ q j)) =ᵐ[volume.restrict L.zone]
      fun q => (∑' j, gpos (L.decay F ξ q j)) - (∑' j, gneg (L.decay F ξ q j)) := by
    filter_upwards [hsumpos, hsumneg] with q hp hn
    have hfun : (fun j => g (L.decay F ξ q j)) =
        fun j => gpos (L.decay F ξ q j) - gneg (L.decay F ξ q j) :=
      funext fun j => hg_eq _
    rw [hfun]
    exact (hp.hasSum.sub hn.hasSum).tsum_eq
  calc L.mean (fun q => ∑' j, g (L.decay F ξ q j))
      = (2 * Real.pi)⁻¹ ^ 2 * ∫ q in L.zone,
          ((∑' j, gpos (L.decay F ξ q j)) - (∑' j, gneg (L.decay F ξ q j))) := by
          unfold Period.mean
          rw [integral_congr_ae htsum_ae]
    _ = L.mean (fun q => ∑' j, gpos (L.decay F ξ q j)) -
          L.mean (fun q => ∑' j, gneg (L.decay F ξ q j)) := by
          unfold Period.mean
          rw [integral_sub hintpos hintneg, mul_sub]
    _ = Real.pi⁻¹ * (∫ κ in Ioi (F.decayMin ξ), gpos κ * κ) -
          Real.pi⁻¹ * (∫ κ in Ioi (F.decayMin ξ), gneg κ * κ) := by
          rw [hmean_pos, hmean_neg]
    _ = Real.pi⁻¹ * ∫ κ in Ioi (F.decayMin ξ), (gpos κ * κ - gneg κ * κ) := by
          rw [← mul_sub, ← integral_sub hipos hineg]
    _ = Real.pi⁻¹ * ∫ κ in Ioi (F.decayMin ξ), g κ * κ := by
          congr 1
          refine setIntegral_congr_fun measurableSet_Ioi fun κ _ => ?_
          rw [hg_eq κ, sub_mul]

theorem integrable_zone {g : ℝ → ℝ} (hg : Measurable g) {ξ : ℝ} (hξ : 0 ≤ F.ε ξ * F.μ ξ * ξ ^ 2)
    (hi : IntegrableOn (fun κ => g κ * κ) (Ioi (F.decayMin ξ))) :
    IntegrableOn (fun q => ∑' j, g (L.decay F ξ q j)) L.zone ∧
      ∀ᵐ q ∂(volume.restrict L.zone), Summable fun j => g (L.decay F ξ q j) :=
  integrable_zone_aux L F hg hξ hi

end CasimirCeiling
