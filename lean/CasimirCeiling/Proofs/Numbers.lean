-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CasimirCeiling.Proofs.Thermal

/-!
# Values for the empty gap

Corollary 3.7: the integrals over the decay constant.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set

namespace CasimirCeiling

private lemma tendsto_pow_mul_exp_neg (n : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => x ^ n * Real.exp (-(c * x))) atTop (𝓝 0) := by
  have hlim : Tendsto (fun x : ℝ => (((n + 1 : ℕ) : ℝ) / c) ^ (n + 1) * x⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).const_mul
      ((((n + 1 : ℕ) : ℝ) / c) ^ (n + 1))
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact mul_nonneg (pow_nonneg hx.le n) (Real.exp_nonneg _)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hm : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hy : 0 ≤ c * x / ((n + 1 : ℕ) : ℝ) := by positivity
    have hexp1 : c * x / ((n + 1 : ℕ) : ℝ) ≤ Real.exp (c * x / ((n + 1 : ℕ) : ℝ)) := by
      linarith [Real.add_one_le_exp (c * x / ((n + 1 : ℕ) : ℝ))]
    have hexp2 : (c * x / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) ≤ Real.exp (c * x) := by
      calc (c * x / ((n + 1 : ℕ) : ℝ)) ^ (n + 1)
          ≤ (Real.exp (c * x / ((n + 1 : ℕ) : ℝ))) ^ (n + 1) := pow_le_pow_left₀ hy hexp1 _
        _ = Real.exp (((n + 1 : ℕ) : ℝ) * (c * x / ((n + 1 : ℕ) : ℝ))) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (c * x) := by congr 1; have := hm.ne'; field_simp
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    calc x ^ n
        = ((((n + 1 : ℕ) : ℝ) / c) ^ (n + 1) * x⁻¹) * (c * x / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) := by
          rw [div_pow, div_pow, mul_pow, pow_succ x n]
          have hm0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := hm.ne'
          have hc0 : c ≠ 0 := hc.ne'
          have hx0 : x ≠ 0 := hx.ne'
          field_simp <;> ring
      _ ≤ ((((n + 1 : ℕ) : ℝ) / c) ^ (n + 1) * x⁻¹) * Real.exp (c * x) :=
          mul_le_mul_of_nonneg_left hexp2 (by positivity)

private lemma hasDerivAt_neg_const_mul (c x : ℝ) :
    HasDerivAt (fun y => -(c * y)) (-c) x := by
  have heq : (fun y : ℝ => -(c * y)) = fun y => (-c) * y := by ext y; ring
  rw [heq]
  simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul (-c)

private lemma integrableOn_and_integral_Ioi_of_antideriv {f f' : ℝ → ℝ} {a : ℝ}
    (hcont : Continuous f)
    (hderiv : ∀ x ∈ Ioi a, HasDerivAt f (f' x) x)
    (hpos : ∀ x ∈ Ioi a, 0 ≤ f' x)
    (hlim : Tendsto f atTop (𝓝 0)) :
    IntegrableOn f' (Ioi a) ∧ ∫ x in Ioi a, f' x = -f a :=
  ⟨integrableOn_Ioi_deriv_of_nonneg hcont.continuousWithinAt hderiv hpos hlim, by
    simpa using integral_Ioi_of_hasDerivAt_of_nonneg hcont.continuousWithinAt hderiv hpos hlim⟩

private lemma integral_exp_neg_Ioi {a c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x => Real.exp (-(c * x))) (Ioi a) ∧
      ∫ x in Ioi a, Real.exp (-(c * x)) = Real.exp (-(c * a)) / c := by
  have h := integrableOn_and_integral_Ioi_of_antideriv
    (f := fun x => -(c⁻¹ * Real.exp (-(c * x)))) (f' := fun x => Real.exp (-(c * x))) (a := a)
    (by fun_prop)
    (fun x _ => by
      have h1 : HasDerivAt (fun y => -(c * y)) (-c) x := hasDerivAt_neg_const_mul c x
      convert (h1.exp.const_mul c⁻¹).neg using 1
      have := hc.ne'; field_simp <;> ring)
    (fun x _ => Real.exp_nonneg _)
    (by
      have h0 : Tendsto (fun x : ℝ => -(c⁻¹ * (x ^ 0 * Real.exp (-(c * x))))) atTop (𝓝 0) := by
        simpa using ((tendsto_pow_mul_exp_neg 0 hc).const_mul c⁻¹).neg
      simpa using h0)
  refine ⟨h.1, ?_⟩
  rw [h.2]; ring

private lemma integral_mul_exp_neg_Ioi {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
    IntegrableOn (fun x => x * Real.exp (-(c * x))) (Ioi a) ∧
      ∫ x in Ioi a, x * Real.exp (-(c * x)) = (c * a + 1) / c ^ 2 * Real.exp (-(c * a)) := by
  have h := integrableOn_and_integral_Ioi_of_antideriv
    (f := fun x => -((c * x + 1) / c ^ 2 * Real.exp (-(c * x))))
    (f' := fun x => x * Real.exp (-(c * x))) (a := a)
    (by fun_prop)
    (fun x _ => by
      have h1 : HasDerivAt (fun y => (c * y + 1) / c ^ 2) (c / c ^ 2) x := by
        simpa using (((hasDerivAt_id x).const_mul c).add_const 1).div_const (c ^ 2)
      have h2 : HasDerivAt (fun y => Real.exp (-(c * y))) (Real.exp (-(c * x)) * (-c)) x :=
        (hasDerivAt_neg_const_mul c x).exp
      convert (h1.mul h2).neg using 1
      have := hc.ne'; field_simp <;> ring)
    (fun x hx => mul_nonneg (ha.trans hx.le) (Real.exp_nonneg _))
    (by
      have h0 : Tendsto (fun x : ℝ =>
          -(c⁻¹ * (x ^ 1 * Real.exp (-(c * x))) + (c ^ 2)⁻¹ * (x ^ 0 * Real.exp (-(c * x))))) atTop (𝓝 0) := by
        simpa using (((tendsto_pow_mul_exp_neg 1 hc).const_mul c⁻¹).add
          ((tendsto_pow_mul_exp_neg 0 hc).const_mul (c ^ 2)⁻¹)).neg
      refine h0.congr fun x => ?_
      have := hc.ne'; field_simp <;> ring)
  refine ⟨h.1, ?_⟩
  rw [h.2]; ring

private lemma integral_sq_mul_exp_neg_Ioi {a c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x => x ^ 2 * Real.exp (-(c * x))) (Ioi a) ∧
      ∫ x in Ioi a, x ^ 2 * Real.exp (-(c * x)) =
        ((c * a) ^ 2 + 2 * (c * a) + 2) / c ^ 3 * Real.exp (-(c * a)) := by
  have h := integrableOn_and_integral_Ioi_of_antideriv
    (f := fun x => -(((c * x) ^ 2 + 2 * (c * x) + 2) / c ^ 3 * Real.exp (-(c * x))))
    (f' := fun x => x ^ 2 * Real.exp (-(c * x))) (a := a)
    (by fun_prop)
    (fun x _ => by
      have hp : HasDerivAt (fun y => c * y) c x := by simpa using (hasDerivAt_id x).const_mul c
      have h1 := (((hp.pow 2).add (hp.const_mul 2)).add_const 2).div_const (c ^ 3)
      have h2 : HasDerivAt (fun y => Real.exp (-(c * y))) (Real.exp (-(c * x)) * (-c)) x :=
        (hasDerivAt_neg_const_mul c x).exp
      convert (h1.mul h2).neg using 1
      simp only [Pi.add_apply, Pi.pow_apply]
      rw [show (2 : ℕ) - 1 = 1 from rfl]
      push_cast
      have := hc.ne'; field_simp <;> ring)
    (fun x _ => mul_nonneg (sq_nonneg x) (Real.exp_nonneg _))
    (by
      have h0 : Tendsto (fun x : ℝ =>
          -(c⁻¹ * (x ^ 2 * Real.exp (-(c * x))) +
            2 * (c ^ 2)⁻¹ * (x ^ 1 * Real.exp (-(c * x))) +
            2 * (c ^ 3)⁻¹ * (x ^ 0 * Real.exp (-(c * x))))) atTop (𝓝 0) := by
        simpa using ((((tendsto_pow_mul_exp_neg 2 hc).const_mul c⁻¹).add
          ((tendsto_pow_mul_exp_neg 1 hc).const_mul (2 * (c ^ 2)⁻¹))).add
          ((tendsto_pow_mul_exp_neg 0 hc).const_mul (2 * (c ^ 3)⁻¹))).neg
      refine h0.congr fun x => ?_
      have := hc.ne'; field_simp <;> ring)
  refine ⟨h.1, ?_⟩
  rw [h.2]; ring

private lemma integral_cube_mul_exp_neg_Ioi {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
    IntegrableOn (fun x => x ^ 3 * Real.exp (-(c * x))) (Ioi a) ∧
      ∫ x in Ioi a, x ^ 3 * Real.exp (-(c * x)) =
        ((c * a) ^ 3 + 3 * (c * a) ^ 2 + 6 * (c * a) + 6) / c ^ 4 * Real.exp (-(c * a)) := by
  have h := integrableOn_and_integral_Ioi_of_antideriv
    (f := fun x => -(((c * x) ^ 3 + 3 * (c * x) ^ 2 + 6 * (c * x) + 6) / c ^ 4 * Real.exp (-(c * x))))
    (f' := fun x => x ^ 3 * Real.exp (-(c * x))) (a := a)
    (by fun_prop)
    (fun x _ => by
      have hp : HasDerivAt (fun y => c * y) c x := by simpa using (hasDerivAt_id x).const_mul c
      have h1 := ((((hp.pow 3).add ((hp.pow 2).const_mul 3)).add (hp.const_mul 6)).add_const 6).div_const (c ^ 4)
      have h2 : HasDerivAt (fun y => Real.exp (-(c * y))) (Real.exp (-(c * x)) * (-c)) x :=
        (hasDerivAt_neg_const_mul c x).exp
      convert (h1.mul h2).neg using 1
      simp only [Pi.add_apply, Pi.pow_apply]
      rw [show (3 : ℕ) - 1 = 2 from rfl, show (2 : ℕ) - 1 = 1 from rfl]
      push_cast
      have := hc.ne'; field_simp <;> ring)
    (fun x hx => mul_nonneg (pow_nonneg (ha.trans hx.le) 3) (Real.exp_nonneg _))
    (by
      have h0 : Tendsto (fun x : ℝ =>
          -(c⁻¹ * (x ^ 3 * Real.exp (-(c * x))) +
            3 * (c ^ 2)⁻¹ * (x ^ 2 * Real.exp (-(c * x))) +
            6 * (c ^ 3)⁻¹ * (x ^ 1 * Real.exp (-(c * x))) +
            6 * (c ^ 4)⁻¹ * (x ^ 0 * Real.exp (-(c * x))))) atTop (𝓝 0) := by
        simpa using (((((tendsto_pow_mul_exp_neg 3 hc).const_mul c⁻¹).add
          ((tendsto_pow_mul_exp_neg 2 hc).const_mul (3 * (c ^ 2)⁻¹))).add
          ((tendsto_pow_mul_exp_neg 1 hc).const_mul (6 * (c ^ 3)⁻¹))).add
          ((tendsto_pow_mul_exp_neg 0 hc).const_mul (6 * (c ^ 4)⁻¹))).neg
      refine h0.congr fun x => ?_
      have := hc.ne'; field_simp <;> ring)
  refine ⟨h.1, ?_⟩
  rw [h.2]; ring

private lemma Decays.integrableOn_mul {g : ℝ → ℝ} (hg : Decays g) {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun κ => g κ * κ) (Ioi a) := by
  obtain ⟨K, x, hx, hK⟩ := hg.2
  refine ((integral_exp_neg_Ioi (a := a) hx).1.const_mul K).mono'
    (hg.1.mul measurable_id).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with κ hκ
  have hκ0 : 0 < κ := lt_of_le_of_lt ha hκ
  rw [Real.norm_eq_abs, mul_comm x κ]
  exact hK κ hκ0

private lemma hasSum_log_one_sub {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    HasSum (fun n : ℕ => y ^ (n + 1) / ((n : ℝ) + 1)) (-Real.log (1 - y)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => by positivity)]
  have hgeom : ∀ (N : ℕ) (t : ℝ), (1 - t) * ∑ k ∈ Finset.range N, t ^ k = 1 - t ^ N := by
    intro N t
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hrem : ∀ N : ℕ, 0 ≤ -Real.log (1 - y) - ∑ k ∈ Finset.range N, y ^ (k + 1) / ((k : ℝ) + 1) ∧
      -Real.log (1 - y) - ∑ k ∈ Finset.range N, y ^ (k + 1) / ((k : ℝ) + 1) ≤ y * (y ^ N / (1 - y)) := by
    intro N
    let R : ℝ → ℝ := fun t => -Real.log (1 - t) - ∑ k ∈ Finset.range N, t ^ (k + 1) / ((k : ℝ) + 1)
    have hR0 : R 0 = 0 := by simp [R]
    have hderiv : ∀ t ∈ Ioo (0 : ℝ) y, HasDerivAt R (t ^ N / (1 - t)) t := by
      intro t ht
      have ht1 : 0 < 1 - t := by linarith [ht.2]
      have hlog : HasDerivAt (fun s => -Real.log (1 - s)) ((1 - t)⁻¹) t := by
        have h1 : HasDerivAt (fun s => 1 - s) (-1) t := by
          have heq : (fun s : ℝ => 1 - s) = fun s => (-1 : ℝ) * s + 1 := by ext s; ring
          rw [heq]
          simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul (-1 : ℝ)).add_const 1
        convert (h1.log ht1.ne').neg using 1
        have := ht1.ne'; field_simp <;> ring
      have hsum : ∀ M : ℕ, HasDerivAt (fun s => ∑ k ∈ Finset.range M, s ^ (k + 1) / ((k : ℝ) + 1))
          (∑ k ∈ Finset.range M, t ^ k) t := by
        intro M
        induction M with
        | zero => simpa using hasDerivAt_const t (0 : ℝ)
        | succ M ih =>
          simp_rw [Finset.sum_range_succ]
          refine ih.add ?_
          convert ((hasDerivAt_pow (M + 1) t).div_const ((M : ℝ) + 1)) using 1
          have : ((M : ℝ) + 1) ≠ 0 := by positivity
          push_cast; field_simp
      convert hlog.sub (hsum N) using 1
      have h1t : 1 - t ≠ 0 := ht1.ne'
      have hg := hgeom N t
      field_simp
      nlinarith
    have hcont : ContinuousOn R (Icc 0 y) := by
      refine ContinuousOn.sub ?_ (continuous_finset_sum _ fun k _ => by fun_prop).continuousOn
      refine ContinuousOn.neg (ContinuousOn.log (by fun_prop) ?_)
      intro t ht; linarith [ht.2]
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope R (fun t => t ^ N / (1 - t)) hy0 hcont hderiv
    have hRy : R y = y * (c ^ N / (1 - c)) := by
      simp only [hR0, sub_zero] at hslope
      rw [eq_div_iff hy0.ne'] at hslope
      linarith
    have hc0 : 0 < c := hc.1
    have hcy : c < y := hc.2
    have h1c : 0 < 1 - c := by linarith
    have h1y : 0 < 1 - y := by linarith
    refine ⟨?_, ?_⟩
    · change 0 ≤ R y
      rw [hRy]; positivity
    · change R y ≤ y * (y ^ N / (1 - y))
      rw [hRy]
      have hdiv : c ^ N / (1 - c) ≤ y ^ N / (1 - y) := by
        rw [div_le_div_iff₀ h1c h1y]
        have hpow : c ^ N ≤ y ^ N := pow_le_pow_left₀ hc0.le hcy.le N
        exact mul_le_mul hpow (by linarith) h1y.le (pow_nonneg hy0.le N)
      exact mul_le_mul_of_nonneg_left hdiv hy0.le
  have h0 : Tendsto (fun N : ℕ => -Real.log (1 - y) - ∑ k ∈ Finset.range N, y ^ (k + 1) / ((k : ℝ) + 1))
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun N : ℕ => y * (y ^ N / (1 - y))) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hy0.le hy1).div_const (1 - y)).const_mul y
    exact squeeze_zero (fun N => (hrem N).1) (fun N => (hrem N).2) hlim
  have h1 := (tendsto_const_nhds (x := -Real.log (1 - y))).sub h0
  simpa using h1

private lemma hasSum_mirrorEnergy {d κ : ℝ} (hd : 0 < d) (hκ : 0 < κ) :
    HasSum (fun n : ℕ => Real.exp (-(2 * ((n : ℝ) + 1) * d * κ)) / ((n : ℝ) + 1)) (-mirrorEnergy d κ) := by
  have hy0 : 0 < Real.exp (-(2 * κ * d)) := Real.exp_pos _
  have hy1 : Real.exp (-(2 * κ * d)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  simp only [mirrorEnergy]
  convert hasSum_log_one_sub hy0 hy1 using 1
  ext n
  rw [← Real.exp_nat_mul]
  congr 2; push_cast; ring

private lemma hasSum_mirrorPressure {d κ : ℝ} (hd : 0 < d) (hκ : 0 < κ) :
    HasSum (fun n : ℕ => 2 * κ * Real.exp (-(2 * ((n : ℝ) + 1) * d * κ))) (mirrorPressure d κ) := by
  have hy0 : 0 < Real.exp (-(2 * κ * d)) := Real.exp_pos _
  have hy1 : Real.exp (-(2 * κ * d)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have h1y : 1 - Real.exp (-(2 * κ * d)) ≠ 0 := by linarith
  have he1 : Real.exp (2 * κ * d) - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by nlinarith))).ne'
  have hgeom := (hasSum_geometric_of_lt_one hy0.le hy1).mul_left (2 * κ * Real.exp (-(2 * κ * d)))
  convert hgeom using 1
  · ext n
    rw [mul_assoc (2 * κ), ← pow_succ', ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  · simp only [mirrorPressure]
    rw [Real.exp_neg] at h1y ⊢
    have hpos : Real.exp (2 * κ * d) ≠ 0 := (Real.exp_pos _).ne'
    field_simp <;> ring

private lemma hasSum_zeta_four_succ :
    HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 4) (Real.pi ^ 4 / 90) := by
  have h := (hasSum_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 4) 1).mpr
    (by simpa using hasSum_zeta_four)
  simpa only [Nat.cast_add, Nat.cast_one] using h

private lemma summable_zeta_three_succ :
    Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 3) := by
  have h := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 3) 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by norm_num))
  simpa only [Nat.cast_add, Nat.cast_one] using h

private lemma integrableOn_mirrorEnergy_mul_sq {d : ℝ} (hd : 0 < d) :
    IntegrableOn (fun κ => mirrorEnergy d κ * κ ^ 2) (Ioi (0 : ℝ)) := by
  refine ((integral_mul_exp_neg_Ioi le_rfl hd).1.const_mul (2 * d)⁻¹).mono'
    ((decays_mirrorEnergy hd).1.mul (measurable_id.pow_const 2)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with κ hκ
  have hb := mirrorEnergy_bounds hd hκ
  have hneg : mirrorEnergy d κ ≤ 0 := by linarith [Real.exp_pos (-(2 * κ * d))]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonpos hneg, abs_of_nonneg (sq_nonneg κ)]
  calc -mirrorEnergy d κ * κ ^ 2
      = (-mirrorEnergy d κ * κ) * κ := by ring
    _ ≤ (Real.exp (-(κ * d)) / (2 * d)) * κ := mul_le_mul_of_nonneg_right hb.2 hκ.le
    _ = (2 * d)⁻¹ * (κ * Real.exp (-(d * κ))) := by rw [mul_comm κ d]; ring

private lemma integrableOn_mirrorPressure_mul_sq {d : ℝ} (hd : 0 < d) :
    IntegrableOn (fun κ => mirrorPressure d κ * κ ^ 2) (Ioi (0 : ℝ)) := by
  refine ((integral_sq_mul_exp_neg_Ioi (a := 0) hd).1.const_mul d⁻¹).mono'
    ((decays_mirrorPressure hd).1.mul (measurable_id.pow_const 2)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with κ hκ
  have hb := mirrorPressure_bounds hd hκ
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hb.1 (sq_nonneg κ))]
  calc mirrorPressure d κ * κ ^ 2
      ≤ (Real.exp (-(κ * d)) / d) * κ ^ 2 := mul_le_mul_of_nonneg_right hb.2 (sq_nonneg κ)
    _ = d⁻¹ * (κ ^ 2 * Real.exp (-(d * κ))) := by rw [mul_comm κ d]; ring

private lemma tendsto_nat_pow_mul_geom_succ (k : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ k * r ^ (N + 1)) atTop (𝓝 0) := by
  have hc : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr0 hr1)
  have h0 : Tendsto (fun N : ℕ => r * ((N : ℝ) ^ k * Real.exp (-(-Real.log r * (N : ℝ))))) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_mul_exp_neg k hc).comp tendsto_natCast_atTop_atTop).const_mul r
  refine h0.congr fun N => ?_
  have hexp : Real.exp (-(-Real.log r * (N : ℝ))) = r ^ N := by
    rw [neg_mul, neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hr0]
  rw [hexp, pow_succ']
  ring

private lemma hasSum_geom_succ {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    HasSum (fun n : ℕ => r ^ (n + 1)) (r / (1 - r)) := by
  convert (hasSum_geometric_of_lt_one hr0.le hr1).mul_left r using 1
  · ext n; rw [pow_succ']
  · rw [div_eq_mul_inv]

private lemma hasSum_nat_mul_geom_succ {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * r ^ (n + 1)) (r / (1 - r) ^ 2) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => by positivity)]
  have h1r : 1 - r ≠ 0 := by linarith
  have hrel : ∀ N : ℕ, (1 - r) * ∑ n ∈ Finset.range N, ((n : ℝ) + 1) * r ^ (n + 1) =
      (∑ n ∈ Finset.range N, r ^ (n + 1)) - (N : ℝ) * r ^ (N + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih]
      push_cast; ring
  have hS0 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, r ^ (n + 1)) atTop (𝓝 (r / (1 - r))) :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun n => by positivity) _).mp (hasSum_geom_succ hr0 hr1)
  have hrem : Tendsto (fun N : ℕ => (N : ℝ) * r ^ (N + 1)) atTop (𝓝 0) := by
    simpa using tendsto_nat_pow_mul_geom_succ 1 hr0 hr1
  have hlim : Tendsto (fun N : ℕ => ((∑ n ∈ Finset.range N, r ^ (n + 1)) - (N : ℝ) * r ^ (N + 1)) / (1 - r))
      atTop (𝓝 ((r / (1 - r) - 0) / (1 - r))) := (hS0.sub hrem).div_const (1 - r)
  have hval : (r / (1 - r) - 0) / (1 - r) = r / (1 - r) ^ 2 := by field_simp <;> ring
  rw [hval] at hlim
  refine hlim.congr fun N => ?_
  rw [← hrel N, mul_div_cancel_left₀ _ h1r]

private lemma hasSum_nat_sq_mul_geom_succ {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * r ^ (n + 1)) (r * (1 + r) / (1 - r) ^ 3) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => by positivity)]
  have h1r : 1 - r ≠ 0 := by linarith
  have hrel : ∀ N : ℕ, (1 - r) * ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ 2 * r ^ (n + 1) =
      2 * (∑ n ∈ Finset.range N, ((n : ℝ) + 1) * r ^ (n + 1)) -
        (∑ n ∈ Finset.range N, r ^ (n + 1)) - (N : ℝ) ^ 2 * r ^ (N + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih]
      push_cast; ring
  have hS0 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, r ^ (n + 1)) atTop (𝓝 (r / (1 - r))) :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun n => by positivity) _).mp (hasSum_geom_succ hr0 hr1)
  have hS1 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, ((n : ℝ) + 1) * r ^ (n + 1))
      atTop (𝓝 (r / (1 - r) ^ 2)) :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun n => by positivity) _).mp (hasSum_nat_mul_geom_succ hr0 hr1)
  have hrem := tendsto_nat_pow_mul_geom_succ 2 hr0 hr1
  have hlim : Tendsto (fun N : ℕ =>
      (2 * (∑ n ∈ Finset.range N, ((n : ℝ) + 1) * r ^ (n + 1)) -
        (∑ n ∈ Finset.range N, r ^ (n + 1)) - (N : ℝ) ^ 2 * r ^ (N + 1)) / (1 - r))
      atTop (𝓝 ((2 * (r / (1 - r) ^ 2) - r / (1 - r) - 0) / (1 - r))) :=
    (((hS1.const_mul 2).sub hS0).sub hrem).div_const (1 - r)
  have hval : (2 * (r / (1 - r) ^ 2) - r / (1 - r) - 0) / (1 - r) = r * (1 + r) / (1 - r) ^ 3 := by
    field_simp <;> ring
  rw [hval] at hlim
  refine hlim.congr fun N => ?_
  rw [← hrel N, mul_div_cancel_left₀ _ h1r]

/-- At `T = 0` the ideal values are one integral over the decay constant. -/
theorem spectralSum_zero_vacuum (C : Constants) (L : Period) {ε₀ μ₀ : ℝ} (hε : 0 < ε₀) (hμ : 0 < μ₀) {g : ℝ → ℝ}
    (hg : Decays g) :
    spectralSum C (vacuum ε₀ μ₀ hε hμ) L 0 g =
      C.hbar * lightSpeed ε₀ μ₀ / (2 * Real.pi ^ 2) * ∫ κ in Ioi (0 : ℝ), g κ * κ ^ 2 := by
  let F := vacuum ε₀ μ₀ hε hμ
  let c := lightSpeed ε₀ μ₀
  have hεμ : 0 < ε₀ * μ₀ := mul_pos hε hμ
  have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hεμ)
  have hdecay : ∀ {ξ : ℝ}, 0 < ξ → F.decayMin ξ = ξ / c := fun {ξ} hξ => by
    simp only [F, c, Fluid.decayMin, vacuum, lightSpeed]
    rw [Real.sqrt_mul hεμ.le, Real.sqrt_sq hξ.le, div_inv_eq_mul, mul_comm]
  have hspec : spectralSum C F L 0 g =
      C.hbar / (2 * Real.pi) * ∫ ξ in Ioi (0 : ℝ), Real.pi⁻¹ * ∫ κ in Ioi (ξ / c), g κ * κ := by
    simp only [spectralSum, Constants.thermalSum, if_true]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ => ?_
    have hξ' : 0 ≤ F.ε ξ * F.μ ξ * ξ ^ 2 := by simp only [F, vacuum]; positivity
    rw [mean_spectral L F hg.1 hξ' (hg.integrableOn_mul (Real.sqrt_nonneg _)), hdecay hξ]
  rw [hspec, integral_const_mul]
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let f : ℝ → ℝ → ℝ := fun κ ξ => (Iio (c * κ)).indicator (fun _ => g κ * κ) ξ
  have hfun_eq : Function.uncurry f = {p : ℝ × ℝ | p.2 < c * p.1}.indicator (fun p => g p.1 * p.1) := by
    ext ⟨κ, ξ⟩
    simp [f, Function.uncurry, Set.indicator_apply]
  have hf_meas : Measurable (Function.uncurry f) := by
    rw [hfun_eq]
    exact ((hg.1.comp measurable_fst).mul measurable_fst).indicator
      (measurableSet_lt measurable_snd (measurable_const.mul measurable_fst))
  have hinner_κ : ∀ {κ : ℝ}, κ ∈ Ioi (0 : ℝ) → ∫ ξ, f κ ξ ∂μ = c * (g κ * κ ^ 2) := fun {κ} hκ => by
    have hκ0 : 0 < κ := hκ
    change ∫ ξ in Ioi (0 : ℝ), (Iio (c * κ)).indicator (fun _ => g κ * κ) ξ = c * (g κ * κ ^ 2)
    rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
        inter_comm, Ioi_inter_Iio, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (mul_pos hc hκ0).le, intervalIntegral.integral_const,
        sub_zero, smul_eq_mul]
    ring
  have hnorm_κ : ∀ {κ : ℝ}, κ ∈ Ioi (0 : ℝ) → ∫ ξ, ‖f κ ξ‖ ∂μ = c * κ * |g κ * κ| := fun {κ} hκ => by
    have hκ0 : 0 < κ := hκ
    have hnorm_eq : (fun ξ => ‖f κ ξ‖) = (Iio (c * κ)).indicator (fun _ => |g κ * κ|) := by
      ext ξ
      simp only [f, Set.indicator_apply, Set.mem_Iio]
      split_ifs <;> simp [Real.norm_eq_abs]
    change ∫ ξ in Ioi (0 : ℝ), ‖f κ ξ‖ = c * κ * |g κ * κ|
    rw [hnorm_eq, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
        inter_comm, Ioi_inter_Iio, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (mul_pos hc hκ0).le, intervalIntegral.integral_const,
        sub_zero, smul_eq_mul]
  have hinner_ξ : ∀ {ξ : ℝ}, ξ ∈ Ioi (0 : ℝ) → ∫ κ, f κ ξ ∂μ = ∫ κ in Ioi (ξ / c), g κ * κ := fun {ξ} hξ => by
    have hξ0 : 0 < ξ := hξ
    have hind_eq : (fun κ => f κ ξ) = (Ioi (ξ / c)).indicator (fun κ => g κ * κ) := by
      ext κ
      by_cases h : ξ < c * κ
      · have h' : ξ / c < κ := (div_lt_iff₀ hc).mpr (by rw [mul_comm]; exact h)
        simp [f, Set.indicator_apply, h, h']
      · have h' : ¬ (ξ / c < κ) := fun hlt => h (by rw [mul_comm]; exact (div_lt_iff₀ hc).mp hlt)
        simp [f, Set.indicator_apply, h, h']
    change ∫ κ in Ioi (0 : ℝ), f κ ξ = ∫ κ in Ioi (ξ / c), g κ * κ
    rw [hind_eq, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        inter_eq_left.mpr (Ioi_subset_Ioi (by positivity))]
  have hf_int : Integrable (Function.uncurry f) (μ.prod μ) := by
    rw [integrable_prod_iff hf_meas.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with κ hκ
      change Integrable ((Iio (c * κ)).indicator (fun _ => g κ * κ)) μ
      rw [integrable_indicator_iff measurableSet_Iio]
      change Integrable (fun _ => g κ * κ) ((volume.restrict (Ioi (0 : ℝ))).restrict (Iio (c * κ)))
      rw [Measure.restrict_restrict measurableSet_Iio, inter_comm, Ioi_inter_Iio]
      exact continuousOn_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    · obtain ⟨K, x, hx, hK⟩ := hg.2
      have hdom : IntegrableOn (fun κ => c * K * (κ * Real.exp (-(x * κ)))) (Ioi (0 : ℝ)) :=
        (integral_mul_exp_neg_Ioi le_rfl hx).1.const_mul (c * K)
      have hint_abs : Integrable (fun κ => c * κ * |g κ * κ|) μ := by
        refine hdom.mono'
          ((measurable_const.mul measurable_id).mul
            (continuous_abs.measurable.comp (hg.1.mul measurable_id))).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with κ hκ
        have hκ0 : 0 < κ := hκ
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        calc c * κ * |g κ * κ|
            ≤ c * κ * (K * Real.exp (-(κ * x))) := mul_le_mul_of_nonneg_left (hK κ hκ0) (by positivity)
          _ = c * K * (κ * Real.exp (-(x * κ))) := by rw [mul_comm κ x]; ring
      refine hint_abs.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with κ hκ
      exact (hnorm_κ hκ).symm
  have hswap := integral_integral_swap hf_int
  have hLHS : ∫ κ, (∫ ξ, f κ ξ ∂μ) ∂μ = c * ∫ κ in Ioi (0 : ℝ), g κ * κ ^ 2 := by
    calc ∫ κ, (∫ ξ, f κ ξ ∂μ) ∂μ
        = ∫ κ in Ioi (0 : ℝ), c * (g κ * κ ^ 2) := setIntegral_congr_fun measurableSet_Ioi fun κ hκ => hinner_κ hκ
      _ = c * ∫ κ in Ioi (0 : ℝ), g κ * κ ^ 2 := integral_const_mul _ _
  have hRHS : ∫ ξ, (∫ κ, f κ ξ ∂μ) ∂μ = ∫ ξ in Ioi (0 : ℝ), ∫ κ in Ioi (ξ / c), g κ * κ :=
    setIntegral_congr_fun measurableSet_Ioi fun ξ hξ => hinner_ξ hξ
  rw [← hRHS, ← hswap, hLHS]
  have := Real.pi_pos.ne'
  simp only [c]
  field_simp <;> ring

theorem integral_mirrorEnergy {d : ℝ} (hd : 0 < d) :
    ∫ κ in Ioi (0 : ℝ), mirrorEnergy d κ * κ ^ 2 = -(Real.pi ^ 4 / (360 * d ^ 3)) := by
  let F : ℕ → ℝ → ℝ := fun n κ => Real.exp (-(2 * ((n : ℝ) + 1) * d * κ)) / ((n : ℝ) + 1) * κ ^ 2
  have hF_int : ∀ n : ℕ, IntegrableOn (F n) (Ioi (0 : ℝ)) := fun n => by
    have hc : 0 < 2 * ((n : ℝ) + 1) * d := by positivity
    have h := (integral_sq_mul_exp_neg_Ioi (a := 0) hc).1.const_mul (((n : ℝ) + 1)⁻¹)
    refine h.congr (Eventually.of_forall fun κ => ?_)
    simp only [F]; ring
  have hF_val : ∀ n : ℕ, ∫ κ in Ioi (0 : ℝ), F n κ = 1 / (4 * d ^ 3) * (1 / ((n : ℝ) + 1) ^ 4) := fun n => by
    have hc : 0 < 2 * ((n : ℝ) + 1) * d := by positivity
    have hfun : F n = fun κ => ((n : ℝ) + 1)⁻¹ * (κ ^ 2 * Real.exp (-(2 * ((n : ℝ) + 1) * d * κ))) := by
      ext κ; simp only [F]; ring
    rw [hfun, integral_const_mul, (integral_sq_mul_exp_neg_Ioi (a := 0) hc).2]
    have hd0 : d ≠ 0 := hd.ne'
    have hn0 : ((n : ℝ) + 1) ≠ 0 := by positivity
    simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add, neg_zero, Real.exp_zero, mul_one]
    field_simp <;> ring
  have hF_norm : ∀ n : ℕ, ∫ κ in Ioi (0 : ℝ), ‖F n κ‖ = 1 / (4 * d ^ 3) * (1 / ((n : ℝ) + 1) ^ 4) := fun n => by
    rw [← hF_val n]
    refine setIntegral_congr_fun measurableSet_Ioi fun κ hκ => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by simp only [F]; positivity)]
  have hsum_val : HasSum (fun n : ℕ => ∫ κ in Ioi (0 : ℝ), F n κ) (Real.pi ^ 4 / (360 * d ^ 3)) := by
    convert hasSum_zeta_four_succ.mul_left (1 / (4 * d ^ 3)) using 1
    · ext n; exact hF_val n
    · have := hd.ne'; field_simp <;> ring
  have hF_sum : Summable fun n : ℕ => ∫ κ in Ioi (0 : ℝ), ‖F n κ‖ := by
    convert hsum_val.summable using 1
    ext n; rw [hF_norm n, hF_val n]
  have hsum_int := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Ioi (0 : ℝ))) hF_int hF_sum
  have htot : ∫ κ in Ioi (0 : ℝ), ∑' n : ℕ, F n κ = Real.pi ^ 4 / (360 * d ^ 3) := hsum_int.unique hsum_val
  have hpt : ∀ κ ∈ Ioi (0 : ℝ), ∑' n : ℕ, F n κ = -(mirrorEnergy d κ * κ ^ 2) := fun κ hκ => by
    have h := (hasSum_mirrorEnergy hd hκ).mul_right (κ ^ 2)
    rw [h.tsum_eq]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_neg] at htot
  linarith

theorem integral_mixedEnergy {d : ℝ} (hd : 0 < d) :
    ∫ κ in Ioi (0 : ℝ), mixedEnergy d κ * κ ^ 2 = 7 / 8 * (Real.pi ^ 4 / (360 * d ^ 3)) := by
  have heq : ∀ κ ∈ Ioi (0 : ℝ),
      mixedEnergy d κ * κ ^ 2 = mirrorEnergy (2 * d) κ * κ ^ 2 - mirrorEnergy d κ * κ ^ 2 := by
    intro κ hκ
    have hκ0 : 0 < κ := hκ
    have h1 : 0 < 1 - Real.exp (-(2 * κ * d)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
    have h2 : 0 < 1 + Real.exp (-(2 * κ * d)) := by positivity
    have hexp : Real.exp (-(2 * κ * (2 * d))) = Real.exp (-(2 * κ * d)) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hlog : mirrorEnergy (2 * d) κ = mirrorEnergy d κ + mixedEnergy d κ := by
      simp only [mirrorEnergy, mixedEnergy, hexp]
      rw [← Real.log_mul h1.ne' h2.ne']
      congr 1; ring
    rw [hlog]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq,
      integral_sub (integrableOn_mirrorEnergy_mul_sq (by linarith)) (integrableOn_mirrorEnergy_mul_sq hd),
      integral_mirrorEnergy (by linarith), integral_mirrorEnergy hd]
  have := hd.ne'; field_simp <;> ring

theorem integral_mirrorPressure {d : ℝ} (hd : 0 < d) :
    ∫ κ in Ioi (0 : ℝ), mirrorPressure d κ * κ ^ 2 = Real.pi ^ 4 / (120 * d ^ 4) := by
  let F : ℕ → ℝ → ℝ := fun n κ => 2 * κ ^ 3 * Real.exp (-(2 * ((n : ℝ) + 1) * d * κ))
  have hF_int : ∀ n : ℕ, IntegrableOn (F n) (Ioi (0 : ℝ)) := fun n => by
    have hc : 0 < 2 * ((n : ℝ) + 1) * d := by positivity
    have h := (integral_cube_mul_exp_neg_Ioi le_rfl hc).1.const_mul 2
    refine h.congr (Eventually.of_forall fun κ => ?_)
    simp only [F]; ring
  have hF_val : ∀ n : ℕ, ∫ κ in Ioi (0 : ℝ), F n κ = 3 / (4 * d ^ 4) * (1 / ((n : ℝ) + 1) ^ 4) := fun n => by
    have hc : 0 < 2 * ((n : ℝ) + 1) * d := by positivity
    have hfun : F n = fun κ => 2 * (κ ^ 3 * Real.exp (-(2 * ((n : ℝ) + 1) * d * κ))) := by
      ext κ; simp only [F]; ring
    rw [hfun, integral_const_mul, (integral_cube_mul_exp_neg_Ioi le_rfl hc).2]
    have hd0 : d ≠ 0 := hd.ne'
    have hn0 : ((n : ℝ) + 1) ≠ 0 := by positivity
    simp only [mul_zero, zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 2 ≠ 0),
      zero_add, neg_zero, Real.exp_zero, mul_one]
    field_simp <;> ring
  have hF_norm : ∀ n : ℕ, ∫ κ in Ioi (0 : ℝ), ‖F n κ‖ = 3 / (4 * d ^ 4) * (1 / ((n : ℝ) + 1) ^ 4) := fun n => by
    rw [← hF_val n]
    refine setIntegral_congr_fun measurableSet_Ioi fun κ hκ => ?_
    have hκ0 : 0 < κ := hκ
    rw [Real.norm_eq_abs, abs_of_nonneg (by simp only [F]; positivity)]
  have hsum_val : HasSum (fun n : ℕ => ∫ κ in Ioi (0 : ℝ), F n κ) (Real.pi ^ 4 / (120 * d ^ 4)) := by
    convert hasSum_zeta_four_succ.mul_left (3 / (4 * d ^ 4)) using 1
    · ext n; exact hF_val n
    · have := hd.ne'; field_simp <;> ring
  have hF_sum : Summable fun n : ℕ => ∫ κ in Ioi (0 : ℝ), ‖F n κ‖ := by
    convert hsum_val.summable using 1
    ext n; rw [hF_norm n, hF_val n]
  have hsum_int := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Ioi (0 : ℝ))) hF_int hF_sum
  have htot : ∫ κ in Ioi (0 : ℝ), ∑' n : ℕ, F n κ = Real.pi ^ 4 / (120 * d ^ 4) := hsum_int.unique hsum_val
  have hpt : ∀ κ ∈ Ioi (0 : ℝ), ∑' n : ℕ, F n κ = mirrorPressure d κ * κ ^ 2 := fun κ hκ => by
    have h := (hasSum_mirrorPressure hd hκ).mul_right (κ ^ 2)
    have hfun : (fun n : ℕ => F n κ) = fun n : ℕ => 2 * κ * Real.exp (-(2 * ((n : ℝ) + 1) * d * κ)) * κ ^ 2 := by
      ext n; simp only [F]; ring
    rw [hfun, h.tsum_eq]
  rwa [setIntegral_congr_fun measurableSet_Ioi hpt] at htot

theorem integral_mixedPressure {d : ℝ} (hd : 0 < d) :
    ∫ κ in Ioi (0 : ℝ), mixedPressure d κ * κ ^ 2 = 7 / 8 * (Real.pi ^ 4 / (120 * d ^ 4)) := by
  have heq : ∀ κ ∈ Ioi (0 : ℝ),
      mixedPressure d κ * κ ^ 2 = mirrorPressure d κ * κ ^ 2 - 2 * (mirrorPressure (2 * d) κ * κ ^ 2) := by
    intro κ hκ
    have hκ0 : 0 < κ := hκ
    have he1 : 1 < Real.exp (2 * κ * d) := Real.one_lt_exp_iff.mpr (by nlinarith)
    have hexp : Real.exp (2 * κ * (2 * d)) = Real.exp (2 * κ * d) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have h1 : Real.exp (2 * κ * d) - 1 ≠ 0 := by linarith
    have h2 : Real.exp (2 * κ * d) + 1 ≠ 0 := by linarith
    have h3 : Real.exp (2 * κ * d) ^ 2 - 1 ≠ 0 := by nlinarith
    simp only [mixedPressure, mirrorPressure, hexp]
    field_simp <;> ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq,
      integral_sub (integrableOn_mirrorPressure_mul_sq hd)
        ((integrableOn_mirrorPressure_mul_sq (by linarith)).const_mul 2),
      integral_const_mul, integral_mirrorPressure hd, integral_mirrorPressure (by linarith)]
  have := hd.ne'; field_simp <;> ring

/-- The term `n = 0` of the energy between ideal mirrors, `ζ(3)/(4π d²)` before the factor `k_B T / 2`. -/
theorem mean_mirrorEnergy_static (F : Fluid) (L : Period) {d : ℝ} (hd : 0 < d) :
    (L.mean fun q => ∑' j, mirrorEnergy d (L.decay F 0 q j)) =
      -((∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) / (4 * Real.pi * d ^ 2)) := by
  have h0 : F.decayMin 0 = 0 := by simp [Fluid.decayMin]
  rw [mean_spectral L F (decays_mirrorEnergy hd).1 (by simp)
        ((decays_mirrorEnergy hd).integrableOn_mul (Real.sqrt_nonneg _)), h0]
  let G : ℕ → ℝ → ℝ := fun n κ => Real.exp (-(2 * ((n : ℝ) + 1) * d * κ)) / ((n : ℝ) + 1) * κ
  have hG_int : ∀ n : ℕ, IntegrableOn (G n) (Ioi (0 : ℝ)) := fun n => by
    have hc : 0 < 2 * ((n : ℝ) + 1) * d := by positivity
    have h := (integral_mul_exp_neg_Ioi le_rfl hc).1.const_mul (((n : ℝ) + 1)⁻¹)
    refine h.congr (Eventually.of_forall fun κ => ?_)
    simp only [G]; ring
  have hG_val : ∀ n : ℕ, ∫ κ in Ioi (0 : ℝ), G n κ = 1 / (4 * d ^ 2) * (1 / ((n : ℝ) + 1) ^ 3) := fun n => by
    have hc : 0 < 2 * ((n : ℝ) + 1) * d := by positivity
    have hfun : G n = fun κ => ((n : ℝ) + 1)⁻¹ * (κ * Real.exp (-(2 * ((n : ℝ) + 1) * d * κ))) := by
      ext κ; simp only [G]; ring
    rw [hfun, integral_const_mul, (integral_mul_exp_neg_Ioi le_rfl hc).2]
    have hd0 : d ≠ 0 := hd.ne'
    have hn0 : ((n : ℝ) + 1) ≠ 0 := by positivity
    simp only [mul_zero, zero_add, neg_zero, Real.exp_zero, mul_one]
    field_simp <;> ring
  have hG_norm : ∀ n : ℕ, ∫ κ in Ioi (0 : ℝ), ‖G n κ‖ = 1 / (4 * d ^ 2) * (1 / ((n : ℝ) + 1) ^ 3) := fun n => by
    rw [← hG_val n]
    refine setIntegral_congr_fun measurableSet_Ioi fun κ hκ => ?_
    have hκ0 : 0 < κ := hκ
    rw [Real.norm_eq_abs, abs_of_nonneg (by simp only [G]; positivity)]
  have hsum_val : HasSum (fun n : ℕ => ∫ κ in Ioi (0 : ℝ), G n κ)
      (1 / (4 * d ^ 2) * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) := by
    convert summable_zeta_three_succ.hasSum.mul_left (1 / (4 * d ^ 2)) using 1
    ext n; exact hG_val n
  have hG_sum : Summable fun n : ℕ => ∫ κ in Ioi (0 : ℝ), ‖G n κ‖ := by
    convert hsum_val.summable using 1
    ext n; rw [hG_norm n, hG_val n]
  have hsum_int := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Ioi (0 : ℝ))) hG_int hG_sum
  have htot : ∫ κ in Ioi (0 : ℝ), ∑' n : ℕ, G n κ = 1 / (4 * d ^ 2) * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3 :=
    hsum_int.unique hsum_val
  have hpt : ∀ κ ∈ Ioi (0 : ℝ), ∑' n : ℕ, G n κ = -(mirrorEnergy d κ * κ) := fun κ hκ => by
    have h := (hasSum_mirrorEnergy hd hκ).mul_right κ
    rw [h.tsum_eq]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_neg] at htot
  have hint : ∫ κ in Ioi (0 : ℝ), mirrorEnergy d κ * κ =
      -(1 / (4 * d ^ 2) * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) := by linarith
  rw [hint]
  have := Real.pi_pos.ne'; have := hd.ne'; field_simp <;> ring

theorem mean_mirrorPressure_static (F : Fluid) (L : Period) {d : ℝ} (hd : 0 < d) :
    (L.mean fun q => ∑' j, mirrorPressure d (L.decay F 0 q j)) =
      (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) / (2 * Real.pi * d ^ 3) := by
  have h0 : F.decayMin 0 = 0 := by simp [Fluid.decayMin]
  rw [mean_spectral L F (decays_mirrorPressure hd).1 (by simp)
        ((decays_mirrorPressure hd).integrableOn_mul (Real.sqrt_nonneg _)), h0]
  let G : ℕ → ℝ → ℝ := fun n κ => 2 * κ ^ 2 * Real.exp (-(2 * ((n : ℝ) + 1) * d * κ))
  have hG_int : ∀ n : ℕ, IntegrableOn (G n) (Ioi (0 : ℝ)) := fun n => by
    have hc : 0 < 2 * ((n : ℝ) + 1) * d := by positivity
    have h := (integral_sq_mul_exp_neg_Ioi (a := 0) hc).1.const_mul 2
    refine h.congr (Eventually.of_forall fun κ => ?_)
    simp only [G]; ring
  have hG_val : ∀ n : ℕ, ∫ κ in Ioi (0 : ℝ), G n κ = 1 / (2 * d ^ 3) * (1 / ((n : ℝ) + 1) ^ 3) := fun n => by
    have hc : 0 < 2 * ((n : ℝ) + 1) * d := by positivity
    have hfun : G n = fun κ => 2 * (κ ^ 2 * Real.exp (-(2 * ((n : ℝ) + 1) * d * κ))) := by
      ext κ; simp only [G]; ring
    rw [hfun, integral_const_mul, (integral_sq_mul_exp_neg_Ioi (a := 0) hc).2]
    have hd0 : d ≠ 0 := hd.ne'
    have hn0 : ((n : ℝ) + 1) ≠ 0 := by positivity
    simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add, neg_zero, Real.exp_zero, mul_one]
    field_simp <;> ring
  have hG_norm : ∀ n : ℕ, ∫ κ in Ioi (0 : ℝ), ‖G n κ‖ = 1 / (2 * d ^ 3) * (1 / ((n : ℝ) + 1) ^ 3) := fun n => by
    rw [← hG_val n]
    refine setIntegral_congr_fun measurableSet_Ioi fun κ hκ => ?_
    have hκ0 : 0 < κ := hκ
    rw [Real.norm_eq_abs, abs_of_nonneg (by simp only [G]; positivity)]
  have hsum_val : HasSum (fun n : ℕ => ∫ κ in Ioi (0 : ℝ), G n κ)
      (1 / (2 * d ^ 3) * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) := by
    convert summable_zeta_three_succ.hasSum.mul_left (1 / (2 * d ^ 3)) using 1
    ext n; exact hG_val n
  have hG_sum : Summable fun n : ℕ => ∫ κ in Ioi (0 : ℝ), ‖G n κ‖ := by
    convert hsum_val.summable using 1
    ext n; rw [hG_norm n, hG_val n]
  have hsum_int := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Ioi (0 : ℝ))) hG_int hG_sum
  have htot : ∫ κ in Ioi (0 : ℝ), ∑' n : ℕ, G n κ = 1 / (2 * d ^ 3) * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3 :=
    hsum_int.unique hsum_val
  have hpt : ∀ κ ∈ Ioi (0 : ℝ), ∑' n : ℕ, G n κ = mirrorPressure d κ * κ := fun κ hκ => by
    have h := (hasSum_mirrorPressure hd hκ).mul_right κ
    have hfun : (fun n : ℕ => G n κ) = fun n : ℕ => 2 * κ * Real.exp (-(2 * ((n : ℝ) + 1) * d * κ)) * κ := by
      ext n; simp only [G]; ring
    rw [hfun, h.tsum_eq]
  rw [setIntegral_congr_fun measurableSet_Ioi hpt] at htot
  rw [htot]
  have := Real.pi_pos.ne'; have := hd.ne'; field_simp <;> ring

set_option maxHeartbeats 1000000 in
-- one long estimate for the energy and the pressure together
/-- The limits at high temperature or large distance: the terms `n ≥ 1` are exponentially small in
`x = 4π k_B T d / (ħ c)`. -/
theorem spectralSum_high_temperature (C : Constants) (L : Period) {ε₀ μ₀ : ℝ} (hε : 0 < ε₀) (hμ : 0 < μ₀) {T d x : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hx : x = 4 * Real.pi * C.kB * T * d / (C.hbar * lightSpeed ε₀ μ₀)) (hx1 : 1 ≤ x) :
    -spectralSum C (vacuum ε₀ μ₀ hε hμ) L T (mirrorEnergy d) ≤
        (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) * C.kB * T / (8 * Real.pi * d ^ 2) +
          C.kB * T / (4 * Real.pi * d ^ 2) * (5 * (1 + x) * Real.exp (-x)) ∧
      spectralSum C (vacuum ε₀ μ₀ hε hμ) L T (mirrorPressure d) ≤
        (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) * C.kB * T / (4 * Real.pi * d ^ 3) +
          C.kB * T / (4 * Real.pi * d ^ 3) * (13 * (1 + x ^ 2) * Real.exp (-x)) := by
  let F := vacuum ε₀ μ₀ hε hμ
  let c := lightSpeed ε₀ μ₀
  let r := Real.exp (-x)
  have hεμ : 0 < ε₀ * μ₀ := mul_pos hε hμ
  have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hεμ)
  have hr0 : 0 < r := Real.exp_pos _
  have hr_le : r ≤ 37 / 100 := by
    have h1 : Real.exp (-x) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-1) ≤ 37 / 100 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith [Real.exp_one_gt_d9]
    exact h1.trans h2
  have hr1 : r < 1 := by linarith
  have h1r : (63 / 100 : ℝ) ≤ 1 - r := by linarith
  have h1r_pos : 0 < 1 - r := by linarith
  have hinv2 : 1 / (1 - r) ^ 2 ≤ 1 / (63 / 100 : ℝ) ^ 2 := by gcongr
  have hinv3 : 1 / (1 - r) ^ 3 ≤ 1 / (63 / 100 : ℝ) ^ 3 := by gcongr
  have hinv4 : 1 / (1 - r) ^ 4 ≤ 1 / (63 / 100 : ℝ) ^ 4 := by gcongr
  have hdecay : ∀ {ξ : ℝ}, 0 < ξ → F.decayMin ξ = ξ / c := fun {ξ} hξ => by
    simp only [F, c, Fluid.decayMin, vacuum, lightSpeed]
    rw [Real.sqrt_mul hεμ.le, Real.sqrt_sq hξ.le, div_inv_eq_mul, mul_comm]
  have hκ₀_eq : ∀ n : ℕ, 2 * d * F.decayMin (C.freq T (n + 1)) = ((n : ℝ) + 1) * x := fun n => by
    have hξ : 0 < C.freq T (n + 1) := by
      simp only [Constants.freq]; have := C.hbar_pos; have := C.kB_pos; have := Real.pi_pos; positivity
    rw [hdecay hξ, hx]
    simp only [Constants.freq, c]
    have := C.hbar_pos.ne'
    have hc0 : lightSpeed ε₀ μ₀ ≠ 0 := hc.ne'
    push_cast; field_simp <;> ring
  have hE_num : (1 - r)⁻¹ * (x * (r / (1 - r) ^ 2) + r / (1 - r)) ≤ 5 * (1 + x) * r := by
    have hEq : (1 - r)⁻¹ * (x * (r / (1 - r) ^ 2) + r / (1 - r)) =
        (x * (1 / (1 - r) ^ 3) + 1 / (1 - r) ^ 2) * r := by
      have := h1r_pos.ne'; field_simp <;> ring
    rw [hEq]
    have hx3 : 1 / (1 - r) ^ 3 ≤ 5 := hinv3.trans (by norm_num)
    have hx2 : 1 / (1 - r) ^ 2 ≤ 5 := hinv2.trans (by norm_num)
    have hmid : x * (1 / (1 - r) ^ 3) + 1 / (1 - r) ^ 2 ≤ 5 * (1 + x) := by nlinarith
    exact mul_le_mul_of_nonneg_right hmid hr0.le
  have hP_num : (1 - r)⁻¹ * (x ^ 2 * (r * (1 + r) / (1 - r) ^ 3) +
      2 * x * (r / (1 - r) ^ 2) + 2 * (r / (1 - r))) ≤ 13 * (1 + x ^ 2) * r := by
    have hEq : (1 - r)⁻¹ * (x ^ 2 * (r * (1 + r) / (1 - r) ^ 3) +
        2 * x * (r / (1 - r) ^ 2) + 2 * (r / (1 - r))) =
        (x ^ 2 * ((1 + r) * (1 / (1 - r) ^ 4)) + 2 * x * (1 / (1 - r) ^ 3) +
          2 * (1 / (1 - r) ^ 2)) * r := by
      have := h1r_pos.ne'; field_simp <;> ring
    rw [hEq]
    have h1r4 : (1 + r) * (1 / (1 - r) ^ 4) ≤ (137 / 100 : ℝ) * (1 / (63 / 100 : ℝ) ^ 4) := by
      have h1pr : 1 + r ≤ 137 / 100 := by linarith
      gcongr
    have h2x : 2 * x ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (x - 1)]
    have hc1 : (1 + r) * (1 / (1 - r) ^ 4) + 1 / (1 - r) ^ 3 ≤ 13 := by
      linarith [h1r4, hinv3,
        show (137 / 100 : ℝ) * (1 / (63 / 100 : ℝ) ^ 4) + 1 / (63 / 100 : ℝ) ^ 3 ≤ 13 by norm_num]
    have hc0 : 1 / (1 - r) ^ 3 + 2 * (1 / (1 - r) ^ 2) ≤ 13 := by
      linarith [hinv3, hinv2,
        show 1 / (63 / 100 : ℝ) ^ 3 + 2 * (1 / (63 / 100 : ℝ) ^ 2) ≤ 13 by norm_num]
    have hmid : x ^ 2 * ((1 + r) * (1 / (1 - r) ^ 4)) + 2 * x * (1 / (1 - r) ^ 3) +
        2 * (1 / (1 - r) ^ 2) ≤ 13 * (1 + x ^ 2) := by
      have h2x_mul : 2 * x * (1 / (1 - r) ^ 3) ≤ (1 + x ^ 2) * (1 / (1 - r) ^ 3) :=
        mul_le_mul_of_nonneg_right h2x (by positivity)
      nlinarith [sq_nonneg x]
    exact mul_le_mul_of_nonneg_right hmid hr0.le
  constructor
  · change -spectralSum C F L T (mirrorEnergy d) ≤ _
    simp only [spectralSum, Constants.thermalSum, if_neg hT.ne', mean_mirrorEnergy_static F L hd]
    let a : ℕ → ℝ := fun n => -(L.mean fun q => ∑' j, mirrorEnergy d (L.decay F (C.freq T (n + 1)) q j))
    let b : ℕ → ℝ := fun n => 1 / (4 * Real.pi * d ^ 2) *
      ((1 - r)⁻¹ * (x * (((n : ℝ) + 1) * r ^ (n + 1)) + r ^ (n + 1)))
    have hb : HasSum b (1 / (4 * Real.pi * d ^ 2) *
        ((1 - r)⁻¹ * (x * (r / (1 - r) ^ 2) + r / (1 - r)))) :=
      ((((hasSum_nat_mul_geom_succ hr0 hr1).mul_left x).add
        (hasSum_geom_succ hr0 hr1)).mul_left (1 - r)⁻¹).mul_left (1 / (4 * Real.pi * d ^ 2))
    have ha_nonneg : ∀ n : ℕ, 0 ≤ a n := fun n => by
      have hξ' : 0 ≤ F.ε (C.freq T (n + 1)) * F.μ (C.freq T (n + 1)) * C.freq T (n + 1) ^ 2 := by
        simp only [F, vacuum]; positivity
      simp only [a]
      rw [mean_spectral L F (decays_mirrorEnergy hd).1 hξ'
            ((decays_mirrorEnergy hd).integrableOn_mul (Real.sqrt_nonneg _)),
          ← mul_neg, ← integral_neg]
      refine mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) (setIntegral_nonneg measurableSet_Ioi fun κ hκ => ?_)
      have hκ_pos : 0 < κ := lt_of_le_of_lt (Real.sqrt_nonneg _) hκ
      have hneg : mirrorEnergy d κ ≤ 0 := by
        linarith [(mirrorEnergy_bounds hd hκ_pos).1, Real.exp_pos (-(2 * κ * d))]
      nlinarith
    have hab : ∀ n : ℕ, a n ≤ b n := fun n => by
      have hξ' : 0 ≤ F.ε (C.freq T (n + 1)) * F.μ (C.freq T (n + 1)) * C.freq T (n + 1) ^ 2 := by
        simp only [F, vacuum]; positivity
      have ha₀ : 0 ≤ F.decayMin (C.freq T (n + 1)) := Real.sqrt_nonneg _
      simp only [a, b]
      rw [mean_spectral L F (decays_mirrorEnergy hd).1 hξ'
            ((decays_mirrorEnergy hd).integrableOn_mul ha₀),
          ← mul_neg, ← integral_neg]
      have hle : ∫ κ in Ioi (F.decayMin (C.freq T (n + 1))), -(mirrorEnergy d κ * κ) ≤
          ∫ κ in Ioi (F.decayMin (C.freq T (n + 1))), (1 - r)⁻¹ * (κ * Real.exp (-(2 * d * κ))) := by
        refine setIntegral_mono_on ((decays_mirrorEnergy hd).integrableOn_mul ha₀).neg
          ((integral_mul_exp_neg_Ioi ha₀ (by linarith : 0 < 2 * d)).1.const_mul (1 - r)⁻¹)
          measurableSet_Ioi fun κ hκ => ?_
        have hκ_pos : 0 < κ := lt_of_le_of_lt ha₀ hκ
        have h2κd : x < 2 * κ * d := by
          have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
          have hnx : x ≤ ((n : ℝ) + 1) * x := by nlinarith
          have hκ_gt : F.decayMin (C.freq T (n + 1)) < κ := hκ
          have h1 : 2 * d * F.decayMin (C.freq T (n + 1)) < 2 * κ * d := by nlinarith
          linarith [hκ₀_eq n]
        have hy_lt_r : Real.exp (-(2 * κ * d)) < r := Real.exp_lt_exp.mpr (by linarith)
        have h1y : 0 < 1 - Real.exp (-(2 * κ * d)) := by linarith
        have hlog : -mirrorEnergy d κ ≤ Real.exp (-(2 * κ * d)) / (1 - r) := by
          simp only [mirrorEnergy]
          calc -Real.log (1 - Real.exp (-(2 * κ * d)))
              = Real.log (1 - Real.exp (-(2 * κ * d)))⁻¹ := (Real.log_inv _).symm
            _ ≤ (1 - Real.exp (-(2 * κ * d)))⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1y)
            _ = Real.exp (-(2 * κ * d)) / (1 - Real.exp (-(2 * κ * d))) := by
                have := h1y.ne'; field_simp <;> ring
            _ ≤ Real.exp (-(2 * κ * d)) / (1 - r) := by
                rw [div_le_div_iff₀ h1y h1r_pos]
                exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _)
        have hmul := mul_le_mul_of_nonneg_right hlog hκ_pos.le
        have hexp_eq : Real.exp (-(2 * κ * d)) = Real.exp (-(2 * d * κ)) := by congr 1; ring
        rw [hexp_eq] at hmul
        linarith [show (1 - r)⁻¹ * (κ * Real.exp (-(2 * d * κ))) =
            Real.exp (-(2 * d * κ)) / (1 - r) * κ by ring,
          show -(mirrorEnergy d κ * κ) = -mirrorEnergy d κ * κ by ring]
      rw [integral_const_mul, (integral_mul_exp_neg_Ioi ha₀ (by linarith : 0 < 2 * d)).2,
          hκ₀_eq n] at hle
      have hexp_r : Real.exp (-(((n : ℝ) + 1) * x)) = r ^ (n + 1) := by
        simp only [r]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [hexp_r] at hle
      calc Real.pi⁻¹ * ∫ κ in Ioi (F.decayMin (C.freq T (n + 1))), -(mirrorEnergy d κ * κ)
          ≤ Real.pi⁻¹ * ((1 - r)⁻¹ * ((((n : ℝ) + 1) * x + 1) / (2 * d) ^ 2 * r ^ (n + 1))) :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr Real.pi_pos.le)
        _ = 1 / (4 * Real.pi * d ^ 2) * ((1 - r)⁻¹ * (x * (((n : ℝ) + 1) * r ^ (n + 1)) + r ^ (n + 1))) := by
            have := Real.pi_pos.ne'; have := hd.ne'; have := h1r_pos.ne'; field_simp <;> ring
    have ha_sum : Summable a := Summable.of_nonneg_of_le ha_nonneg hab hb.summable
    have htsum : ∑' n : ℕ, a n ≤ 1 / (4 * Real.pi * d ^ 2) * (5 * (1 + x) * r) :=
      (hasSum_le hab ha_sum.hasSum hb).trans (mul_le_mul_of_nonneg_left hE_num (by have := Real.pi_pos; positivity))
    have htsum' : -(∑' n : ℕ, L.mean fun q => ∑' j, mirrorEnergy d (L.decay F (C.freq T (n + 1)) q j)) ≤
        1 / (4 * Real.pi * d ^ 2) * (5 * (1 + x) * r) := by
      rw [← tsum_neg]; exact htsum
    have hmul := mul_le_mul_of_nonneg_left htsum' (mul_nonneg C.kB_pos.le hT.le)
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hd0 : d ≠ 0 := hd.ne'
    have hL : -(C.kB * T * (-((∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) / (4 * Real.pi * d ^ 2)) / 2 +
          ∑' n : ℕ, L.mean fun q => ∑' j, mirrorEnergy d (L.decay F (C.freq T (n + 1)) q j))) =
        (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) * C.kB * T / (8 * Real.pi * d ^ 2) +
          C.kB * T * -(∑' n : ℕ, L.mean fun q => ∑' j, mirrorEnergy d (L.decay F (C.freq T (n + 1)) q j)) := by
      field_simp <;> ring
    have hR : C.kB * T * (1 / (4 * Real.pi * d ^ 2) * (5 * (1 + x) * r)) =
        C.kB * T / (4 * Real.pi * d ^ 2) * (5 * (1 + x) * Real.exp (-x)) := by
      simp only [r]; field_simp <;> ring
    rw [hL, ← hR]
    exact add_le_add le_rfl hmul
  · change spectralSum C F L T (mirrorPressure d) ≤ _
    simp only [spectralSum, Constants.thermalSum, if_neg hT.ne', mean_mirrorPressure_static F L hd]
    let a : ℕ → ℝ := fun n => L.mean fun q => ∑' j, mirrorPressure d (L.decay F (C.freq T (n + 1)) q j)
    let b : ℕ → ℝ := fun n => 1 / (4 * Real.pi * d ^ 3) * ((1 - r)⁻¹ *
      (x ^ 2 * (((n : ℝ) + 1) ^ 2 * r ^ (n + 1)) +
        2 * x * (((n : ℝ) + 1) * r ^ (n + 1)) + 2 * r ^ (n + 1)))
    have hb : HasSum b (1 / (4 * Real.pi * d ^ 3) * ((1 - r)⁻¹ *
        (x ^ 2 * (r * (1 + r) / (1 - r) ^ 3) + 2 * x * (r / (1 - r) ^ 2) + 2 * (r / (1 - r))))) :=
      ((((((hasSum_nat_sq_mul_geom_succ hr0 hr1).mul_left (x ^ 2)).add
        ((hasSum_nat_mul_geom_succ hr0 hr1).mul_left (2 * x))).add
        ((hasSum_geom_succ hr0 hr1).mul_left 2)).mul_left (1 - r)⁻¹).mul_left
        (1 / (4 * Real.pi * d ^ 3)))
    have ha_nonneg : ∀ n : ℕ, 0 ≤ a n := fun n => by
      have hξ' : 0 ≤ F.ε (C.freq T (n + 1)) * F.μ (C.freq T (n + 1)) * C.freq T (n + 1) ^ 2 := by
        simp only [F, vacuum]; positivity
      simp only [a]
      rw [mean_spectral L F (decays_mirrorPressure hd).1 hξ'
            ((decays_mirrorPressure hd).integrableOn_mul (Real.sqrt_nonneg _))]
      refine mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) (setIntegral_nonneg measurableSet_Ioi fun κ hκ => ?_)
      have hκ_pos : 0 < κ := lt_of_le_of_lt (Real.sqrt_nonneg _) hκ
      exact mul_nonneg (mirrorPressure_bounds hd hκ_pos).1 hκ_pos.le
    have hab : ∀ n : ℕ, a n ≤ b n := fun n => by
      have hξ' : 0 ≤ F.ε (C.freq T (n + 1)) * F.μ (C.freq T (n + 1)) * C.freq T (n + 1) ^ 2 := by
        simp only [F, vacuum]; positivity
      simp only [a, b]
      rw [mean_spectral L F (decays_mirrorPressure hd).1 hξ'
            ((decays_mirrorPressure hd).integrableOn_mul (Real.sqrt_nonneg _))]
      have hle : ∫ κ in Ioi (F.decayMin (C.freq T (n + 1))), mirrorPressure d κ * κ ≤
          ∫ κ in Ioi (F.decayMin (C.freq T (n + 1))), 2 * (1 - r)⁻¹ * (κ ^ 2 * Real.exp (-(2 * d * κ))) := by
        refine setIntegral_mono_on ((decays_mirrorPressure hd).integrableOn_mul (Real.sqrt_nonneg _))
          ((integral_sq_mul_exp_neg_Ioi (a := F.decayMin (C.freq T (n + 1)))
            (by linarith : 0 < 2 * d)).1.const_mul (2 * (1 - r)⁻¹))
          measurableSet_Ioi fun κ hκ => ?_
        have hκ_pos : 0 < κ := lt_of_le_of_lt (Real.sqrt_nonneg _) hκ
        have h2κd : x < 2 * κ * d := by
          have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
          have hnx : x ≤ ((n : ℝ) + 1) * x := by nlinarith
          have hκ_gt : F.decayMin (C.freq T (n + 1)) < κ := hκ
          have h1 : 2 * d * F.decayMin (C.freq T (n + 1)) < 2 * κ * d := by nlinarith
          linarith [hκ₀_eq n]
        have hy_lt_r : Real.exp (-(2 * κ * d)) < r := Real.exp_lt_exp.mpr (by linarith)
        have h1y : 0 < 1 - Real.exp (-(2 * κ * d)) := by linarith
        have he1 : 0 < Real.exp (2 * κ * d) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by nlinarith))
        have hmp : mirrorPressure d κ = 2 * κ * Real.exp (-(2 * κ * d)) / (1 - Real.exp (-(2 * κ * d))) := by
          simp only [mirrorPressure]
          rw [Real.exp_neg]
          have hpos : Real.exp (2 * κ * d) ≠ 0 := (Real.exp_pos _).ne'
          have h1y' : 1 - (Real.exp (2 * κ * d))⁻¹ ≠ 0 := by rw [← Real.exp_neg]; exact h1y.ne'
          have he1' : Real.exp (2 * κ * d) - 1 ≠ 0 := he1.ne'
          field_simp <;> ring
        have hbound : mirrorPressure d κ ≤ 2 * κ * Real.exp (-(2 * κ * d)) / (1 - r) := by
          rw [hmp, div_le_div_iff₀ h1y h1r_pos]
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have hmul := mul_le_mul_of_nonneg_right hbound hκ_pos.le
        have hexp_eq : Real.exp (-(2 * κ * d)) = Real.exp (-(2 * d * κ)) := by congr 1; ring
        rw [hexp_eq] at hmul
        linarith [show 2 * (1 - r)⁻¹ * (κ ^ 2 * Real.exp (-(2 * d * κ))) =
            2 * κ * Real.exp (-(2 * d * κ)) / (1 - r) * κ by ring]
      rw [integral_const_mul,
          (integral_sq_mul_exp_neg_Ioi (a := F.decayMin (C.freq T (n + 1))) (by linarith : 0 < 2 * d)).2,
          hκ₀_eq n] at hle
      have hexp_r : Real.exp (-(((n : ℝ) + 1) * x)) = r ^ (n + 1) := by
        simp only [r]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [hexp_r] at hle
      calc Real.pi⁻¹ * ∫ κ in Ioi (F.decayMin (C.freq T (n + 1))), mirrorPressure d κ * κ
          ≤ Real.pi⁻¹ * (2 * (1 - r)⁻¹ * (((((n : ℝ) + 1) * x) ^ 2 + 2 * (((n : ℝ) + 1) * x) + 2) /
              (2 * d) ^ 3 * r ^ (n + 1))) :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr Real.pi_pos.le)
        _ = 1 / (4 * Real.pi * d ^ 3) * ((1 - r)⁻¹ *
              (x ^ 2 * (((n : ℝ) + 1) ^ 2 * r ^ (n + 1)) +
                2 * x * (((n : ℝ) + 1) * r ^ (n + 1)) + 2 * r ^ (n + 1))) := by
            have := Real.pi_pos.ne'; have := hd.ne'; have := h1r_pos.ne'; field_simp <;> ring
    have ha_sum : Summable a := Summable.of_nonneg_of_le ha_nonneg hab hb.summable
    have htsum : ∑' n : ℕ, L.mean (fun q => ∑' j, mirrorPressure d (L.decay F (C.freq T (n + 1)) q j)) ≤
        1 / (4 * Real.pi * d ^ 3) * (13 * (1 + x ^ 2) * r) :=
      (hasSum_le hab ha_sum.hasSum hb).trans (mul_le_mul_of_nonneg_left hP_num (by have := Real.pi_pos; positivity))
    have hmul := mul_le_mul_of_nonneg_left htsum (mul_nonneg C.kB_pos.le hT.le)
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hd0 : d ≠ 0 := hd.ne'
    have hL : ∀ Z A : ℝ, C.kB * T * (Z / (2 * Real.pi * d ^ 3) / 2 + A) =
        Z * C.kB * T / (4 * Real.pi * d ^ 3) + C.kB * T * A := fun Z A => by
      field_simp
      ring
    have hR : ∀ Q : ℝ, C.kB * T * (1 / (4 * Real.pi * d ^ 3) * Q) = C.kB * T / (4 * Real.pi * d ^ 3) * Q := fun Q => by
      ring
    rw [hR] at hmul
    rw [hL]
    exact add_le_add le_rfl hmul

/-- A fluid in which light is slower than in the empty gap has smaller ideal values. -/
theorem spectralSum_le_vacuum (C : Constants) (F : Fluid) (L : Period) {ε₀ μ₀ : ℝ} (hε : 0 < ε₀) (hμ : 0 < μ₀)
    (hF : ∀ ξ, 0 < ξ → ε₀ * μ₀ ≤ F.ε ξ * F.μ ξ) {T : ℝ} (hT : 0 ≤ T) {g : ℝ → ℝ} (hg : Decays g)
    (h0 : ∀ κ, 0 < κ → 0 ≤ g κ) :
    spectralSum C F L T g ≤ spectralSum C (vacuum ε₀ μ₀ hε hμ) L T g := by
  let V := vacuum ε₀ μ₀ hε hμ
  change spectralSum C F L T g ≤ spectralSum C V L T g
  rw [spectralSum_eq C F L hg hT, spectralSum_eq C V L hg hT]
  have hstatic : (L.mean fun q => ∑' j, g (L.decay F 0 q j)) =
      (L.mean fun q => ∑' j, g (L.decay V 0 q j)) := by
    simp only [Period.decay, Fluid.decay, sq, mul_zero, add_zero]
  rw [hstatic]
  refine add_le_add le_rfl ?_
  have hFi := integrable_spectral C F L hg hT
  have hVi := integrable_spectral C V L hg hT
  rw [integral_prod _ hFi, integral_prod _ hVi]
  refine integral_mono_ae hFi.integral_prod_left hVi.integral_prod_left ?_
  filter_upwards [freqMeasure_pos C hT] with ξ hξ
  rw [← mean_eq, ← mean_eq]
  have hFξ : 0 ≤ F.ε ξ * F.μ ξ * ξ ^ 2 :=
    mul_nonneg (mul_nonneg (F.ε_pos ξ hξ).le (F.μ_pos ξ hξ).le) (sq_nonneg ξ)
  have hVξ : 0 ≤ V.ε ξ * V.μ ξ * ξ ^ 2 := by simp only [V, vacuum]; positivity
  have hFmin_nonneg : 0 ≤ F.decayMin ξ := Real.sqrt_nonneg _
  have hVmin_nonneg : 0 ≤ V.decayMin ξ := Real.sqrt_nonneg _
  rw [mean_spectral L F hg.1 hFξ (hg.integrableOn_mul hFmin_nonneg),
      mean_spectral L V hg.1 hVξ (hg.integrableOn_mul hVmin_nonneg)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.pi_pos.le)
  have hmin : V.decayMin ξ ≤ F.decayMin ξ :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (hF ξ hξ) (sq_nonneg ξ))
  refine setIntegral_mono_set (hg.integrableOn_mul hVmin_nonneg) ?_
    (Eventually.of_forall fun _ h => Ioi_subset_Ioi hmin h)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with κ hκ
  have hκ0 : 0 < κ := lt_of_le_of_lt hVmin_nonneg hκ
  exact mul_nonneg (h0 κ hκ0) hκ0.le

end CasimirCeiling
