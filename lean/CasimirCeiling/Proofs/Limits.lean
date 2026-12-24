-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CasimirCeiling.Defs.Main

/-!
# The derivative of a limit

If functions converge and their derivatives do not change fast, the limit is differentiable. This is used for the term
`n = 0`, the limit `ξ → 0`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set

namespace CasimirCeiling

/-- If `J_t → J₀` near `d` and the derivatives `f_t` satisfy `|f_t(x) - f_t(d)| ≤ C |x - d|`, then `J₀` is differentiable
at `d`, and `f_t(d)` converges to its derivative. -/
theorem hasDerivAt_of_tendsto {α : Type*} {l : Filter α} [l.NeBot] {J f : α → ℝ → ℝ} {J₀ : ℝ → ℝ} {d δ C : ℝ}
    (hδ : 0 < δ) (hJ : ∀ x, |x - d| ≤ δ → Tendsto (fun t => J t x) l (𝓝 (J₀ x)))
    (hf : ∀ᶠ t in l, ∀ x, |x - d| ≤ δ → HasDerivAt (J t) (f t x) x ∧ |f t x - f t d| ≤ C * |x - d|) :
    ∃ p, HasDerivAt J₀ p d ∧ Tendsto (fun t => f t d) l (𝓝 p) := by
  have hC : 0 ≤ C := by
    obtain ⟨t, ht⟩ := hf.exists
    have hx : |(d + δ) - d| ≤ δ := by simp [abs_of_pos hδ]
    have h1 := (ht (d + δ) hx).2
    rw [add_sub_cancel_left, abs_of_pos hδ] at h1
    have h2 : 0 ≤ C * δ := le_trans (abs_nonneg _) h1
    nlinarith
  have hquad : ∀ t,
      (∀ x, |x - d| ≤ δ → HasDerivAt (J t) (f t x) x ∧ |f t x - f t d| ≤ C * |x - d|) →
      ∀ x, |x - d| ≤ δ → |J t x - J t d - f t d * (x - d)| ≤ C * |x - d| ^ 2 := by
    intro t ht x hx
    rcases lt_trichotomy x d with hxd | rfl | hdx
    · have hy_bound : ∀ y ∈ Icc x d, |y - d| ≤ δ := fun y hy => by
        rw [abs_of_nonpos (sub_nonpos.mpr hy.2)]
        have h1 : -(x - d) ≤ δ := (neg_le_abs _).trans hx
        linarith [hy.1]
      have hcont : ContinuousOn (J t) (Icc x d) := fun y hy =>
        (ht y (hy_bound y hy)).1.continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ (J t) (Ioo x d) := fun y hy =>
        (ht y (hy_bound y ⟨hy.1.le, hy.2.le⟩)).1.differentiableAt.differentiableWithinAt
      obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope (J t) hxd hcont hdiff
      have hcδ : |c - d| ≤ δ := hy_bound c ⟨hc.1.le, hc.2.le⟩
      have hfc : f t c = (J t d - J t x) / (d - x) := (ht c hcδ).1.deriv.symm.trans hderiv
      have hJeq : J t d - J t x = f t c * (d - x) := by
        rw [hfc, div_mul_cancel₀ _ (sub_ne_zero.mpr hxd.ne')]
      have heq : J t x - J t d - f t d * (x - d) = (f t c - f t d) * (x - d) := by
        linear_combination -hJeq
      have hcd : |c - d| ≤ |x - d| := by
        rw [abs_of_neg (sub_neg.mpr hc.2), abs_of_neg (sub_neg.mpr hxd)]
        linarith [hc.1]
      rw [heq, abs_mul]
      calc |f t c - f t d| * |x - d|
          ≤ (C * |c - d|) * |x - d| := mul_le_mul_of_nonneg_right (ht c hcδ).2 (abs_nonneg _)
        _ ≤ (C * |x - d|) * |x - d| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcd hC) (abs_nonneg _)
        _ = C * |x - d| ^ 2 := by ring
    · simp
    · have hy_bound : ∀ y ∈ Icc d x, |y - d| ≤ δ := fun y hy => by
        rw [abs_of_nonneg (sub_nonneg.mpr hy.1)]
        have h1 : x - d ≤ δ := (le_abs_self _).trans hx
        linarith [hy.2]
      have hcont : ContinuousOn (J t) (Icc d x) := fun y hy =>
        (ht y (hy_bound y hy)).1.continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ (J t) (Ioo d x) := fun y hy =>
        (ht y (hy_bound y ⟨hy.1.le, hy.2.le⟩)).1.differentiableAt.differentiableWithinAt
      obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope (J t) hdx hcont hdiff
      have hcδ : |c - d| ≤ δ := hy_bound c ⟨hc.1.le, hc.2.le⟩
      have hfc : f t c = (J t x - J t d) / (x - d) := (ht c hcδ).1.deriv.symm.trans hderiv
      have hJeq : J t x - J t d = f t c * (x - d) := by
        rw [hfc, div_mul_cancel₀ _ (sub_ne_zero.mpr hdx.ne')]
      have heq : J t x - J t d - f t d * (x - d) = (f t c - f t d) * (x - d) := by
        linear_combination hJeq
      have hcd : |c - d| ≤ |x - d| := by
        rw [abs_of_pos (sub_pos.mpr hc.1), abs_of_pos (sub_pos.mpr hdx)]
        linarith [hc.2]
      rw [heq, abs_mul]
      calc |f t c - f t d| * |x - d|
          ≤ (C * |c - d|) * |x - d| := mul_le_mul_of_nonneg_right (ht c hcδ).2 (abs_nonneg _)
        _ ≤ (C * |x - d|) * |x - d| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcd hC) (abs_nonneg _)
        _ = C * |x - d| ^ 2 := by ring
  have hcauchy : Cauchy (Filter.map (fun t => f t d) l) := by
    rw [Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, fun ε hε => ?_⟩
    set h : ℝ := min δ (ε / (4 * (C + 1)))
    have hh_pos : 0 < h := lt_min hδ (div_pos hε (by positivity))
    have hh_le : h ≤ δ := min_le_left _ _
    have hCh : 2 * C * h < ε / 2 := by
      have h1 : h * (4 * (C + 1)) ≤ ε :=
        (le_div_iff₀ (by positivity)).mp (min_le_right δ _)
      have h2 : 4 * C * h + 4 * h ≤ ε := by
        linarith [show 4 * C * h + 4 * h = h * (4 * (C + 1)) by ring]
      linarith
    have h2Ch2 : 2 * C * h ^ 2 < ε * h / 2 :=
      calc 2 * C * h ^ 2
          = (2 * C * h) * h := by ring
        _ < (ε / 2) * h := mul_lt_mul_of_pos_right hCh hh_pos
        _ = ε * h / 2 := by ring
    have hdh : |(d + h) - d| ≤ δ := by
      rw [add_sub_cancel_left, abs_of_pos hh_pos]
      exact hh_le
    have hd0 : |d - d| ≤ δ := by simp [hδ.le]
    have hev1 : ∀ᶠ t in l, |J t (d + h) - J₀ (d + h)| < ε * h / 8 := by
      simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp (hJ (d + h) hdh)) (ε * h / 8) (by positivity)
    have hev2 : ∀ᶠ t in l, |J t d - J₀ d| < ε * h / 8 := by
      simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp (hJ d hd0)) (ε * h / 8) (by positivity)
    have hev : ∀ᶠ t in l,
        (∀ x, |x - d| ≤ δ → HasDerivAt (J t) (f t x) x ∧ |f t x - f t d| ≤ C * |x - d|) ∧
        |J t (d + h) - J₀ (d + h)| < ε * h / 8 ∧
        |J t d - J₀ d| < ε * h / 8 :=
      hf.and (hev1.and hev2)
    refine ⟨(fun t => f t d) '' {t |
        (∀ x, |x - d| ≤ δ → HasDerivAt (J t) (f t x) x ∧ |f t x - f t d| ≤ C * |x - d|) ∧
        |J t (d + h) - J₀ (d + h)| < ε * h / 8 ∧
        |J t d - J₀ d| < ε * h / 8},
      Filter.image_mem_map hev, ?_⟩
    rintro _ ⟨t₁, ⟨ht₁, ht₁_dh, ht₁_d⟩, rfl⟩ _ ⟨t₂, ⟨ht₂, ht₂_dh, ht₂_d⟩, rfl⟩
    rw [Real.dist_eq]
    have hb1 : |J t₁ (d + h) - J t₁ d - f t₁ d * h| ≤ C * h ^ 2 := by
      simpa [add_sub_cancel_left, abs_of_pos hh_pos] using hquad t₁ ht₁ (d + h) hdh
    have hb2 : |J t₂ (d + h) - J t₂ d - f t₂ d * h| ≤ C * h ^ 2 := by
      simpa [add_sub_cancel_left, abs_of_pos hh_pos] using hquad t₂ ht₂ (d + h) hdh
    have hmul : |(f t₁ d - f t₂ d) * h| < ε * h := by
      rw [sub_mul, abs_lt]
      rcases abs_le.mp hb1 with ⟨_, _⟩
      rcases abs_le.mp hb2 with ⟨_, _⟩
      rcases abs_lt.mp ht₁_dh with ⟨_, _⟩
      rcases abs_lt.mp ht₂_dh with ⟨_, _⟩
      rcases abs_lt.mp ht₁_d with ⟨_, _⟩
      rcases abs_lt.mp ht₂_d with ⟨_, _⟩
      constructor <;> linarith
    rw [abs_mul, abs_of_pos hh_pos] at hmul
    nlinarith
  obtain ⟨p, hp⟩ := CompleteSpace.complete hcauchy
  have hp' : Tendsto (fun t => f t d) l (𝓝 p) := hp
  have hbound : ∀ x, |x - d| ≤ δ → |J₀ x - J₀ d - p * (x - d)| ≤ C * |x - d| ^ 2 := by
    intro x hx
    have hmul_lim : Tendsto (fun t => f t d * (x - d)) l (𝓝 (p * (x - d))) :=
      hp'.mul tendsto_const_nhds
    have hsub_lim : Tendsto (fun t => J t x - J t d - f t d * (x - d)) l
        (𝓝 (J₀ x - J₀ d - p * (x - d))) :=
      ((hJ x hx).sub (hJ d (by simp [hδ.le]))).sub hmul_lim
    have hlim : Tendsto (fun t => |J t x - J t d - f t d * (x - d)|) l
        (𝓝 |J₀ x - J₀ d - p * (x - d)|) :=
      (continuous_abs.tendsto _).comp hsub_lim
    have hev : ∀ᶠ t in l, |J t x - J t d - f t d * (x - d)| ≤ C * |x - d| ^ 2 :=
      hf.mono fun t ht => hquad t ht x hx
    exact le_of_tendsto hlim hev
  have hderiv : HasDerivAt J₀ p d := by
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    rw [Metric.eventually_nhds_iff]
    refine ⟨min δ (c / (C + 1)), lt_min hδ (div_pos hc (by positivity)), ?_⟩
    intro x hx
    rw [Real.dist_eq] at hx
    have hx1 : |x - d| ≤ δ := (lt_min_iff.mp hx).1.le
    have hx2 : |x - d| ≤ c / (C + 1) := (lt_min_iff.mp hx).2.le
    have hCx : C * |x - d| ≤ c := by
      calc C * |x - d|
          ≤ (C + 1) * |x - d| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ = |x - d| * (C + 1) := mul_comm _ _
        _ ≤ c := (le_div_iff₀ (by positivity)).mp hx2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, mul_comm (x - d) p]
    calc |J₀ x - J₀ d - p * (x - d)|
        ≤ C * |x - d| ^ 2 := hbound x hx1
      _ = (C * |x - d|) * |x - d| := by ring
      _ ≤ c * |x - d| := mul_le_mul_of_nonneg_right hCx (abs_nonneg _)
  exact ⟨p, hderiv, hp'⟩

end CasimirCeiling
