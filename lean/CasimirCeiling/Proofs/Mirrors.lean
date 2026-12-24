-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CasimirCeiling.Proofs.Static

/-!
# Ideal mirrors

For `R₁ = R₂ = -1` the round trip is `P²`, for `R₁ = -1`, `R₂ = 1` it is `-P²`. So ideal mirrors reach the limits.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set

namespace CasimirCeiling

section Many
variable {ι : Type*} {κ : ι → ℝ} {d : ℝ}

/-! ### The entries of `1` and `-1` -/

private theorem mir_entry_self (i : ι) :
    entry (LinearMap.id : Amp ι →ₗ[ℂ] Amp ι) i i = 1 := by
  classical
  first
    | exact lp.single_apply_self (E := fun _ : ι => ℂ) 2 i (1 : ℂ)
    | simp [entry]

private theorem mir_entry_ne {i k : ι} (h : i ≠ k) :
    entry (LinearMap.id : Amp ι →ₗ[ℂ] Amp ι) i k = 0 := by
  classical
  first
    | exact lp.single_apply_ne (E := fun _ : ι => ℂ) 2 k (1 : ℂ) h
    | simp [entry, h]

private theorem mir_entry_neg (R : Amp ι →ₗ[ℂ] Amp ι) (i k : ι) :
    entry (-R) i k = -entry R i k := by
  first
    | rfl
    | simp [entry]

private theorem mir_sect_id [DecidableEq ι] (S : Finset ι) :
    sect (LinearMap.id : Amp ι →ₗ[ℂ] Amp ι) S = 1 := by
  ext i j
  by_cases h : i = j
  · subst h
    rw [Matrix.one_apply_eq]
    exact mir_entry_self (i : ι)
  · rw [Matrix.one_apply_ne h]
    exact mir_entry_ne fun e => h (Subtype.ext e)

private theorem mir_sect_neg_id [DecidableEq ι] (S : Finset ι) :
    sect (-LinearMap.id : Amp ι →ₗ[ℂ] Amp ι) S = -1 := by
  rw [← mir_sect_id S]
  ext i j
  exact mir_entry_neg LinearMap.id (i : ι) (j : ι)

private theorem mir_contraction_id : IsContraction (LinearMap.id : Amp ι →ₗ[ℂ] Amp ι) :=
  fun _ => le_rfl

private theorem mir_contraction_neg_id : IsContraction (-LinearMap.id : Amp ι →ₗ[ℂ] Amp ι) := by
  intro a
  exact (norm_neg a).le

/-! ### The determinants for finitely many waves -/

private theorem mir_ring_el {R : Type*} [Ring R] (D : R) : 1 - D * -1 * (D * -1) = 1 - D * D := by
  simp

private theorem mir_ring_mix {R : Type*} [Ring R] (D : R) : 1 - D * -1 * (D * 1) = 1 + D * D := by
  simp

private theorem mir_one_sub_diag {n : Type*} [DecidableEq n] (f : n → ℂ) :
    (1 : Matrix n n ℂ) - Matrix.diagonal f = Matrix.diagonal fun j => 1 - f j := by
  rw [← Matrix.diagonal_one]
  exact Matrix.diagonal_sub _ _

private theorem mir_one_add_diag {n : Type*} [DecidableEq n] (f : n → ℂ) :
    (1 : Matrix n n ℂ) + Matrix.diagonal f = Matrix.diagonal fun j => 1 + f j := by
  rw [← Matrix.diagonal_one]
  exact Matrix.diagonal_add _ _

private theorem mir_det_electric [DecidableEq ι] (p : ι → ℂ) (S : Finset ι) :
    (1 - Matrix.diagonal (fun j : S => p j) * sect (-LinearMap.id : Amp ι →ₗ[ℂ] Amp ι) S *
      (Matrix.diagonal (fun j : S => p j) * sect (-LinearMap.id : Amp ι →ₗ[ℂ] Amp ι) S)).det =
      ∏ j ∈ S, (1 - p j * p j) := by
  have h : (1 - Matrix.diagonal (fun j : S => p j) * sect (-LinearMap.id : Amp ι →ₗ[ℂ] Amp ι) S *
      (Matrix.diagonal (fun j : S => p j) * sect (-LinearMap.id : Amp ι →ₗ[ℂ] Amp ι) S)) =
      Matrix.diagonal fun j : S => 1 - p j * p j := by
    refine Eq.trans (b := 1 - Matrix.diagonal (fun j : S => p j) * Matrix.diagonal (fun j : S => p j)) ?_ ?_
    · rw [mir_sect_neg_id S]
      exact mir_ring_el _
    · rw [Matrix.diagonal_mul_diagonal]
      exact mir_one_sub_diag _
  refine (congrArg Matrix.det h).trans ?_
  rw [Matrix.det_diagonal]
  exact Finset.prod_coe_sort S (fun j => 1 - p j * p j)

private theorem mir_det_mixed [DecidableEq ι] (p : ι → ℂ) (S : Finset ι) :
    (1 - Matrix.diagonal (fun j : S => p j) * sect (-LinearMap.id : Amp ι →ₗ[ℂ] Amp ι) S *
      (Matrix.diagonal (fun j : S => p j) * sect (LinearMap.id : Amp ι →ₗ[ℂ] Amp ι) S)).det =
      ∏ j ∈ S, (1 + p j * p j) := by
  have h : (1 - Matrix.diagonal (fun j : S => p j) * sect (-LinearMap.id : Amp ι →ₗ[ℂ] Amp ι) S *
      (Matrix.diagonal (fun j : S => p j) * sect (LinearMap.id : Amp ι →ₗ[ℂ] Amp ι) S)) =
      Matrix.diagonal fun j : S => 1 + p j * p j := by
    refine Eq.trans (b := 1 + Matrix.diagonal (fun j : S => p j) * Matrix.diagonal (fun j : S => p j)) ?_ ?_
    · rw [mir_sect_neg_id S, mir_sect_id S]
      exact mir_ring_mix _
    · rw [Matrix.diagonal_mul_diagonal]
      exact mir_one_add_diag _
  refine (congrArg Matrix.det h).trans ?_
  rw [Matrix.det_diagonal]
  exact Finset.prod_coe_sort S (fun j => 1 + p j * p j)

private theorem mir_exp_sq (k x : ℝ) :
    Real.exp (-(k * x)) * Real.exp (-(k * x)) = Real.exp (-(2 * k * x)) := by
  rw [← Real.exp_add]
  congr 1
  ring

private theorem mir_factor_electric {k x : ℝ} (hk : 0 < k) (hx : 0 < x) :
    (1 : ℂ) - ((Real.exp (-(k * x)) : ℝ) : ℂ) * ((Real.exp (-(k * x)) : ℝ) : ℂ) =
      ((Real.exp (mirrorEnergy x k) : ℝ) : ℂ) := by
  have hlt : Real.exp (-(2 * k * x)) < 1 := by
    refine Real.exp_lt_one_iff.2 ?_
    have := mul_pos hk hx
    linarith
  have h : 1 - Real.exp (-(k * x)) * Real.exp (-(k * x)) = Real.exp (mirrorEnergy x k) := by
    rw [mir_exp_sq, mirrorEnergy, Real.exp_log (sub_pos.2 hlt)]
  rw [← h, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one]

private theorem mir_factor_mixed (k x : ℝ) :
    (1 : ℂ) + ((Real.exp (-(k * x)) : ℝ) : ℂ) * ((Real.exp (-(k * x)) : ℝ) : ℂ) =
      ((Real.exp (mixedEnergy x k) : ℝ) : ℂ) := by
  have hpos : 0 < 1 + Real.exp (-(2 * k * x)) := add_pos one_pos (Real.exp_pos _)
  have h : 1 + Real.exp (-(k * x)) * Real.exp (-(k * x)) = Real.exp (mixedEnergy x k) := by
    rw [mir_exp_sq, mixedEnergy, Real.exp_log hpos]
  rw [← h, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_one]

/-- If the determinants for finitely many waves are `exp (∑ e_j)`, then `logDet` is the sum of all `e_j`. -/
private theorem mir_logDet_aux [DecidableEq ι] {R₁ R₂ : Amp ι →ₗ[ℂ] Amp ι} (h₁ : IsContraction R₁)
    (h₂ : IsContraction R₂) (hκ : ∀ j, 0 < κ j)
    (hs : ∀ x : ℝ, 0 < x → Summable fun j => Real.exp (-(κ j * x))) (hd : 0 < d) (e : ι → ℝ)
    (he : Summable e)
    (hdet : ∀ S : Finset ι,
      (1 - Matrix.diagonal (fun j : S => ((Real.exp (-(κ j * d)) : ℝ) : ℂ)) * sect R₁ S *
        (Matrix.diagonal (fun j : S => ((Real.exp (-(κ j * d)) : ℝ) : ℂ)) * sect R₂ S)).det =
        ((Real.exp (∑ j ∈ S, e j) : ℝ) : ℂ)) :
    logDet κ R₁ R₂ d = ∑' j, e j := by
  have hp : ∀ j, ‖((Real.exp (-(κ j * d)) : ℝ) : ℂ)‖ = Real.exp (-(κ j * d)) := fun j => by
    rw [Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
  have hp1 : ∀ j, ‖((Real.exp (-(κ j * d)) : ℝ) : ℂ)‖ ≤ 1 := fun j => by
    rw [hp j]
    refine Real.exp_le_one_iff.2 ?_
    have := mul_pos (hκ j) hd
    linarith
  have hps : Summable fun j => ‖((Real.exp (-(κ j * d)) : ℝ) : ℂ)‖ := by
    simp only [hp]
    exact hs d hd
  have hlim := tendsto_finite_det h₁ h₂ (p := fun j => ((Real.exp (-(κ j * d)) : ℝ) : ℂ)) hp1 hps
  have hr : roundTrip (fun j => Real.exp (-(κ j * d))) R₁ R₂ =
      roundTripC (fun j => ((Real.exp (-(κ j * d)) : ℝ) : ℂ)) R₁ R₂ := roundTrip_eq _ _ _
  have hsum : Tendsto (fun S : Finset ι => ∑ j ∈ S, e j) atTop (𝓝 (∑' j, e j)) := he.hasSum
  have hexp : Tendsto (fun S : Finset ι => Real.exp (∑ j ∈ S, e j)) atTop (𝓝 (Real.exp (∑' j, e j))) :=
    (Real.continuous_exp.tendsto _).comp hsum
  have hlim2 : Tendsto (fun S : Finset ι => ((Real.exp (∑ j ∈ S, e j) : ℝ) : ℂ)) atTop
      (𝓝 ((Real.exp (∑' j, e j) : ℝ) : ℂ)) := (Complex.continuous_ofReal.tendsto _).comp hexp
  have heq : fredholmDet (roundTrip (fun j => Real.exp (-(κ j * d))) R₁ R₂) =
      ((Real.exp (∑' j, e j) : ℝ) : ℂ) := by
    rw [hr]
    exact tendsto_nhds_unique hlim (hlim2.congr fun S => (hdet S).symm)
  show Real.log ‖fredholmDet (roundTrip (fun j => Real.exp (-(κ j * d))) R₁ R₂)‖ = _
  rw [heq, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp, Real.log_exp]

private theorem mir_summable_mixedEnergy (hκ : ∀ j, 0 < κ j)
    (hs : ∀ x : ℝ, 0 < x → Summable fun j => Real.exp (-(κ j * x))) (hd : 0 < d) :
    Summable fun j => mixedEnergy d (κ j) :=
  Summable.of_nonneg_of_le (fun j => (mixedEnergy_bounds hd (hκ j)).1)
    (fun j => (mixedEnergy_bounds hd (hκ j)).2) (hs d hd)

theorem logDet_electric (hκ : ∀ j, 0 < κ j) (hs : ∀ x : ℝ, 0 < x → Summable fun j => Real.exp (-(κ j * x)))
    (hd : 0 < d) : logDet κ (-LinearMap.id) (-LinearMap.id) d = ∑' j, mirrorEnergy d (κ j) := by
  classical
  refine mir_logDet_aux mir_contraction_neg_id mir_contraction_neg_id hκ hs hd
    (fun j => mirrorEnergy d (κ j)) (summable_mirrorEnergy hκ hs hd) fun S => ?_
  refine (mir_det_electric (fun j => ((Real.exp (-(κ j * d)) : ℝ) : ℂ)) S).trans ?_
  rw [Real.exp_sum, Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun j _ => mir_factor_electric (hκ j) hd

theorem logDet_mixed (hκ : ∀ j, 0 < κ j) (hs : ∀ x : ℝ, 0 < x → Summable fun j => Real.exp (-(κ j * x)))
    (hd : 0 < d) : logDet κ (-LinearMap.id) LinearMap.id d = ∑' j, mixedEnergy d (κ j) := by
  classical
  refine mir_logDet_aux mir_contraction_neg_id mir_contraction_id hκ hs hd
    (fun j => mixedEnergy d (κ j)) (mir_summable_mixedEnergy hκ hs hd) fun S => ?_
  refine (mir_det_mixed (fun j => ((Real.exp (-(κ j * d)) : ℝ) : ℂ)) S).trans ?_
  rw [Real.exp_sum, Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun j _ => mir_factor_mixed (κ j) d

private theorem mir_exp_div_le {k x y : ℝ} (hk : 0 < k) (hx : 0 < x) (hxy : x ≤ y) :
    Real.exp (-(k * y)) / y ≤ Real.exp (-(k * x)) / x :=
  div_le_div₀ (Real.exp_pos _).le
    (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hxy hk.le))) hx hxy

theorem deriv_logDet_electric (hκ : ∀ j, 0 < κ j)
    (hs : ∀ x : ℝ, 0 < x → Summable fun j => Real.exp (-(κ j * x))) (hd : 0 < d) :
    deriv (logDet κ (-LinearMap.id) (-LinearMap.id)) d = ∑' j, mirrorPressure d (κ j) := by
  have hd2 : 0 < d / 2 := half_pos hd
  have hu : Summable fun j => Real.exp (-(κ j * (d / 2))) / (d / 2) := (hs (d / 2) hd2).div_const _
  have hmem : d ∈ Ioo (d / 2) (2 * d) := ⟨by linarith, by linarith⟩
  have key : HasDerivAt (fun x => ∑' j, mirrorEnergy x (κ j)) (∑' j, mirrorPressure d (κ j)) d := by
    refine hasDerivAt_tsum_of_isPreconnected (g := fun j x => mirrorEnergy x (κ j))
      (g' := fun j x => mirrorPressure x (κ j)) (t := Ioo (d / 2) (2 * d)) (y₀ := d)
      hu isOpen_Ioo isPreconnected_Ioo (fun j y hy => ?_) (fun j y hy => ?_) hmem
      (summable_mirrorEnergy hκ hs hd) hmem
    · exact hasDerivAt_mirrorEnergy (hd2.trans hy.1) (hκ j)
    · have b := mirrorPressure_bounds (hd2.trans hy.1) (hκ j)
      show ‖mirrorPressure y (κ j)‖ ≤ Real.exp (-(κ j * (d / 2))) / (d / 2)
      rw [Real.norm_eq_abs, abs_of_nonneg b.1]
      exact b.2.trans (mir_exp_div_le (hκ j) hd2 hy.1.le)
  have ev : logDet κ (-LinearMap.id) (-LinearMap.id) =ᶠ[𝓝 d] fun x => ∑' j, mirrorEnergy x (κ j) := by
    filter_upwards [Ioi_mem_nhds hd] with x hx
    exact logDet_electric hκ hs (mem_Ioi.1 hx)
  exact (key.congr_of_eventuallyEq ev).deriv

theorem deriv_logDet_mixed (hκ : ∀ j, 0 < κ j)
    (hs : ∀ x : ℝ, 0 < x → Summable fun j => Real.exp (-(κ j * x))) (hd : 0 < d) :
    deriv (logDet κ (-LinearMap.id) LinearMap.id) d = -∑' j, mixedPressure d (κ j) := by
  have hd2 : 0 < d / 2 := half_pos hd
  have hu : Summable fun j => Real.exp (-(κ j * (d / 2))) / (d / 2) := (hs (d / 2) hd2).div_const _
  have hmem : d ∈ Ioo (d / 2) (2 * d) := ⟨by linarith, by linarith⟩
  have key : HasDerivAt (fun x => ∑' j, mixedEnergy x (κ j)) (∑' j, -mixedPressure d (κ j)) d := by
    refine hasDerivAt_tsum_of_isPreconnected (g := fun j x => mixedEnergy x (κ j))
      (g' := fun j x => -mixedPressure x (κ j)) (t := Ioo (d / 2) (2 * d)) (y₀ := d)
      hu isOpen_Ioo isPreconnected_Ioo (fun j y hy => ?_) (fun j y hy => ?_) hmem
      (mir_summable_mixedEnergy hκ hs hd) hmem
    · exact hasDerivAt_mixedEnergy y (κ j)
    · have b := mixedPressure_bounds (hd2.trans hy.1) (hκ j)
      show ‖-mixedPressure y (κ j)‖ ≤ Real.exp (-(κ j * (d / 2))) / (d / 2)
      rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg b.1]
      exact b.2.trans (mir_exp_div_le (hκ j) hd2 hy.1.le)
  have ev : logDet κ (-LinearMap.id) LinearMap.id =ᶠ[𝓝 d] fun x => ∑' j, mixedEnergy x (κ j) := by
    filter_upwards [Ioi_mem_nhds hd] with x hx
    exact logDet_mixed hκ hs (mem_Ioi.1 hx)
  rw [(key.congr_of_eventuallyEq ev).deriv, tsum_neg]

end Many

variable {F : Fluid} {L : Period} {d : ℝ}

/-! ### The waves at `ξ = 0` -/

private theorem mir_decay_zero (F : Fluid) (L : Period) (q : Plane) (j : L.Wave) :
    L.decay F 0 q j = ‖q + (j.1 : Plane)‖ := by
  show √(‖q + (j.1 : Plane)‖ ^ 2 + F.ε 0 * F.μ 0 * (0 : ℝ) ^ 2) = _
  have h : F.ε 0 * F.μ 0 * (0 : ℝ) ^ 2 = 0 := by ring
  rw [h, add_zero, Real.sqrt_sq (norm_nonneg _)]

private theorem mir_zone_ae {p : Plane → Prop} (h : ∀ᵐ q ∂(volume.restrict L.zone), p q) :
    ∀ᵐ q ∂L.zoneMeasure, p q := by
  show ∀ᵐ q ∂(ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ 2) • volume.restrict L.zone), p q
  exact Measure.ae_smul_measure h _

private theorem mir_integrableOn {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun κ : ℝ => Real.exp (-(κ * a)) * κ) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := a) (by norm_num) one_pos ha
  refine h.congr_fun (fun κ _ => ?_) measurableSet_Ioi
  show κ ^ (1 : ℝ) * Real.exp (-a * κ ^ (1 : ℝ)) = Real.exp (-(κ * a)) * κ
  have e : -a * κ = -(κ * a) := by ring
  rw [Real.rpow_one, e]
  exact mul_comm _ _

private theorem mir_summable_zone (F : Fluid) (L : Period) :
    ∀ᵐ q ∂(volume.restrict L.zone), ∀ x : ℝ, 0 < x →
      Summable fun j => Real.exp (-(L.decay F 0 q j * x)) := by
  have h : ∀ n : ℕ, ∀ᵐ q ∂(volume.restrict L.zone),
      Summable fun j => Real.exp (-(L.decay F 0 q j * (1 / ((n : ℝ) + 1)))) := by
    intro n
    have ha : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hm : Measurable fun κ : ℝ => Real.exp (-(κ * (1 / ((n : ℝ) + 1)))) :=
      (by fun_prop : Continuous fun κ : ℝ => Real.exp (-(κ * (1 / ((n : ℝ) + 1))))).measurable
    have hξ : 0 ≤ F.ε 0 * F.μ 0 * (0 : ℝ) ^ 2 := by simp
    have hmin : (0 : ℝ) ≤ F.decayMin 0 := Real.sqrt_nonneg _
    exact (integrable_zone L F hm hξ ((mir_integrableOn ha).mono_set (Ioi_subset_Ioi hmin))).2
  filter_upwards [ae_all_iff.2 h] with q hq x hx
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
  have hdec : ∀ j, 0 ≤ L.decay F 0 q j := fun j => Real.sqrt_nonneg _
  exact Summable.of_nonneg_of_le (fun j => (Real.exp_pos _).le)
    (fun j => Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hn.le (hdec j)))) (hq n)

private theorem mir_pos_zone (F : Fluid) (L : Period) :
    ∀ᵐ q ∂(volume.restrict L.zone), ∀ j, 0 < L.decay F 0 q j := by
  refine ae_all_iff.2 fun j => ?_
  have h : ∀ᵐ q ∂(volume : Measure Plane), q ∉ ({-(j.1 : Plane)} : Set Plane) :=
    (Set.countable_singleton (-(j.1 : Plane))).ae_notMem volume
  filter_upwards [ae_restrict_of_ae h] with q hq
  rw [mir_decay_zero, norm_pos_iff]
  intro h0
  exact hq (mem_singleton_iff.2 (eq_neg_of_add_eq_zero_left h0))

/-- The waves at `ξ = 0` between bodies whose reflection does not depend on the frequency. -/
theorem waveFamily_zero (F : Fluid) (L : Period) {R₁ R₂ : Amp L.Wave →ₗ[ℂ] Amp L.Wave} (h₁ : IsContraction R₁)
    (h₂ : IsContraction R₂) : WaveFamily L.zoneMeasure (L.decay F 0) (fun _ => R₁) fun _ => R₂ where
  measurable_decay j := by
    have h : Measurable fun q : Plane => ‖q + (j.1 : Plane)‖ :=
      (by fun_prop : Continuous fun q : Plane => ‖q + (j.1 : Plane)‖).measurable
    simpa only [mir_decay_zero] using h
  measurable₁ _ _ := measurable_const
  measurable₂ _ _ := measurable_const
  pos := mir_zone_ae (mir_pos_zone F L)
  contraction₁ := Filter.Eventually.of_forall fun _ => h₁
  contraction₂ := Filter.Eventually.of_forall fun _ => h₂
  summable := mir_zone_ae (mir_summable_zone F L)
  integrable _ hx := integrable_spectral_zone F L (decays_mirrorEnergy hx) le_rfl

/-! ### The limit `ξ → 0` -/

private theorem mir_static_aux (B₁ B₂ : Body F L) {g : ℝ → ℝ} (hg : Decays g)
    (h : ∀ ξ : ℝ, 0 < ξ → ∀ q : Plane, (∀ j, 0 < L.decay F ξ q j) →
      (∀ x : ℝ, 0 < x → Summable fun j => Real.exp (-(L.decay F ξ q j * x))) →
      logDet (L.decay F ξ q) (B₁.refl ξ q) (B₂.refl ξ q) d = ∑' j, g (L.decay F ξ q j)) :
    staticLogDet B₁ B₂ d = L.mean fun q => ∑' j, g (L.decay F 0 q j) := by
  have hlim : Tendsto (zoneLogDet B₁ B₂ d) (𝓝[>] 0)
      (𝓝 (L.mean fun q => ∑' j, g (L.decay F 0 q j))) := by
    refine (tendsto_mean_spectral F L hg).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ξ hξ
    have hξ' : 0 < ξ := mem_Ioi.1 hξ
    have w := waveFamily_zone B₁ B₂ hξ'
    show (L.mean fun q => ∑' j, g (L.decay F ξ q j)) =
      L.mean fun q => logDet (L.decay F ξ q) (B₁.refl ξ q) (B₂.refl ξ q) d
    refine (mean_eq _).trans (Eq.trans ?_ (mean_eq _).symm)
    refine integral_congr_ae ?_
    filter_upwards [w.pos, w.summable] with q h1 h2
    exact (h ξ hξ' q h1 h2).symm
  exact hlim.limUnder_eq

theorem staticLogDet_electric (F : Fluid) (L : Period) (hd : 0 < d) :
    staticLogDet (electricMirror F L) (electricMirror F L) d =
      L.mean fun q => ∑' j, mirrorEnergy d (L.decay F 0 q j) :=
  mir_static_aux (electricMirror F L) (electricMirror F L) (decays_mirrorEnergy hd)
    fun _ _ _ h1 h2 => logDet_electric h1 h2 hd

theorem staticLogDet_mixed (F : Fluid) (L : Period) (hd : 0 < d) :
    staticLogDet (electricMirror F L) (magneticMirror F L) d =
      L.mean fun q => ∑' j, mixedEnergy d (L.decay F 0 q j) :=
  mir_static_aux (electricMirror F L) (magneticMirror F L) (decays_mixedEnergy hd)
    fun _ _ _ h1 h2 => logDet_mixed h1 h2 hd

theorem hasDerivAt_static_electric (F : Fluid) (L : Period) (hd : 0 < d) :
    HasDerivAt (staticLogDet (electricMirror F L) (electricMirror F L))
      (L.mean fun q => ∑' j, mirrorPressure d (L.decay F 0 q j)) d := by
  have w := waveFamily_zero F L (mir_contraction_neg_id (ι := L.Wave)) (mir_contraction_neg_id (ι := L.Wave))
  have k : HasDerivAt
      (fun x => ∫ q, logDet (L.decay F 0 q) (-LinearMap.id) (-LinearMap.id) x ∂L.zoneMeasure)
      (∫ q, deriv (logDet (L.decay F 0 q) (-LinearMap.id) (-LinearMap.id)) d ∂L.zoneMeasure) d :=
    (w.hasDerivAt hd).1
  have e : (∫ q, deriv (logDet (L.decay F 0 q) (-LinearMap.id) (-LinearMap.id)) d ∂L.zoneMeasure) =
      L.mean fun q => ∑' j, mirrorPressure d (L.decay F 0 q j) := by
    refine Eq.trans ?_ (mean_eq _).symm
    refine integral_congr_ae ?_
    filter_upwards [w.pos, w.summable] with q h1 h2
    exact deriv_logDet_electric h1 h2 hd
  refine (k.congr_deriv e).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hd] with x hx
  have hx' : 0 < x := mem_Ioi.1 hx
  refine (staticLogDet_electric F L hx').trans ((mean_eq _).trans ?_)
  refine integral_congr_ae ?_
  filter_upwards [w.pos, w.summable] with q h1 h2
  exact (logDet_electric h1 h2 hx').symm

theorem hasDerivAt_static_mixed (F : Fluid) (L : Period) (hd : 0 < d) :
    HasDerivAt (staticLogDet (electricMirror F L) (magneticMirror F L))
      (-(L.mean fun q => ∑' j, mixedPressure d (L.decay F 0 q j))) d := by
  have w := waveFamily_zero F L (mir_contraction_neg_id (ι := L.Wave)) (mir_contraction_id (ι := L.Wave))
  have k : HasDerivAt
      (fun x => ∫ q, logDet (L.decay F 0 q) (-LinearMap.id) LinearMap.id x ∂L.zoneMeasure)
      (∫ q, deriv (logDet (L.decay F 0 q) (-LinearMap.id) LinearMap.id) d ∂L.zoneMeasure) d :=
    (w.hasDerivAt hd).1
  have e : (∫ q, deriv (logDet (L.decay F 0 q) (-LinearMap.id) LinearMap.id) d ∂L.zoneMeasure) =
      -(L.mean fun q => ∑' j, mixedPressure d (L.decay F 0 q j)) := by
    rw [mean_eq, ← MeasureTheory.integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [w.pos, w.summable] with q h1 h2
    exact deriv_logDet_mixed h1 h2 hd
  refine (k.congr_deriv e).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hd] with x hx
  have hx' : 0 < x := mem_Ioi.1 hx
  refine (staticLogDet_mixed F L hx').trans ((mean_eq _).trans ?_)
  refine integral_congr_ae ?_
  filter_upwards [w.pos, w.summable] with q h1 h2
  exact (logDet_mixed h1 h2 hx').symm

end CasimirCeiling
