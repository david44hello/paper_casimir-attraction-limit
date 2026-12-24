-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CasimirCeiling.Proofs.Waves

/-!
# The derivative does not change fast

`h = Φ' / Φ` is holomorphic for `Re z > 0`, where `Φ(z)` is the Fredholm determinant for the width `z` of the gap. Its
real part is bounded by Theorems 3.2 and 3.4, because a complex width only multiplies the reflection operators by phases.
The theorem of Borel and Carathéodory bounds the change of `h`. This replaces Vitali's theorem.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set

namespace CasimirCeiling

variable {ι : Type*} {κ : ι → ℝ} {d : ℝ} {R₁ R₂ : Amp ι →ₗ[ℂ] Amp ι}

/-- The entries of `D ∘ R` for a diagonal operator `D`. -/
private theorem lip_entry_diag {D R : Amp ι →ₗ[ℂ] Amp ι} {p : ι → ℂ}
    (hD : ∀ (a : Amp ι) (j : ι), D a j = p j * a j) (i k : ι) :
    entry (D ∘ₗ R) i k = p i * entry R i k := by
  unfold entry
  first
    | exact hD _ _
    | (rw [LinearMap.comp_apply]; exact hD _ _)
    | simp only [LinearMap.comp_apply, hD]

/-- Factors `p` in the decay factors move into the reflection operators. -/
private theorem lip_roundTrip_phase {D : Amp ι →ₗ[ℂ] Amp ι} {p e E : ι → ℂ}
    (hD : ∀ (a : Amp ι) (j : ι), D a j = p j * a j) (hE : ∀ j, E j = p j * e j)
    (R₁ R₂ : Amp ι →ₗ[ℂ] Amp ι) :
    roundTripC E R₁ R₂ = roundTripC e (D ∘ₗ R₁) (D ∘ₗ R₂) := by
  funext i j
  have h : ∀ k, entry (D ∘ₗ R₁) i k * e k * entry (D ∘ₗ R₂) k j =
      p i * (entry R₁ i k * E k * entry R₂ k j) := by
    intro k
    rw [lip_entry_diag hD, lip_entry_diag hD, hE k]
    ring
  have h2 : ∑' k, entry (D ∘ₗ R₁) i k * e k * entry (D ∘ₗ R₂) k j =
      p i * ∑' k, entry R₁ i k * E k * entry R₂ k j :=
    (tsum_congr h).trans tsum_mul_left
  unfold roundTripC
  rw [h2, hE i]
  ring

/-- A complex width is a real width with other contractions. -/
private theorem lip_shift (h₁ : IsContraction R₁) (h₂ : IsContraction R₂) (κ : ι → ℝ) (b : ℝ) :
    ∃ S₁ S₂ : Amp ι →ₗ[ℂ] Amp ι, IsContraction S₁ ∧ IsContraction S₂ ∧ ∀ x : ℝ,
      roundTripC (fun j => Complex.exp (-(κ j * ((x : ℂ) + (b : ℂ) * Complex.I)))) R₁ R₂ =
        roundTrip (fun j => Real.exp (-(κ j * x))) S₁ S₂ := by
  obtain ⟨D, hD1, hD⟩ := exists_diagOp
    (fun j => Complex.exp (((-(κ j * b) : ℝ) : ℂ) * Complex.I))
    (fun j => (Complex.norm_exp_ofReal_mul_I (-(κ j * b))).le)
  refine ⟨D ∘ₗ R₁, D ∘ₗ R₂, hD1.comp h₁, hD1.comp h₂, fun x => ?_⟩
  rw [roundTrip_eq]
  refine lip_roundTrip_phase hD (fun j => ?_) R₁ R₂
  show Complex.exp (-((κ j : ℂ) * ((x : ℂ) + (b : ℂ) * Complex.I))) =
    Complex.exp (((-(κ j * b) : ℝ) : ℂ) * Complex.I) * ((Real.exp (-(κ j * x)) : ℝ) : ℂ)
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `Re (w / z)` by the real scalar product. -/
private theorem lip_re_div (w z : ℂ) :
    (w / z).re = 2 * inner ℝ z w / ‖z‖ ^ 2 / 2 := by
  have h : inner ℝ z w = w.re * z.re + w.im * z.im := by
    rw [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [h, Complex.div_re, Complex.normSq_eq_norm_sq]
  ring

/-- `(ln |γ|)' = Re (γ' / γ)`. -/
private theorem lip_log_norm {γ : ℝ → ℂ} {γ' : ℂ} {a : ℝ} (hγ : HasDerivAt γ γ' a) (h0 : γ a ≠ 0) :
    HasDerivAt (fun x => Real.log ‖γ x‖) (γ' / γ a).re a := by
  have e : (fun x => Real.log ‖γ x‖) = fun x => Real.log (‖γ x‖ ^ 2) / 2 := by
    funext x
    rw [Real.log_pow]
    push_cast
    ring
  have h1 : HasDerivAt (fun x => ‖γ x‖ ^ 2) (2 * inner ℝ (γ a) γ') a := hγ.norm_sq
  have h2 : ‖γ a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr h0)
  have h3 : HasDerivAt (fun x => Real.log (‖γ x‖ ^ 2) / 2)
      (2 * inner ℝ (γ a) γ' / ‖γ a‖ ^ 2 / 2) a := (h1.log h2).div_const 2
  rw [e, lip_re_div]
  exact h3

/-- The derivative of `L = ln |F|` along a horizontal line. -/
private theorem lip_line {F : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℂ F z) (h0 : F z ≠ 0) {L : ℝ → ℝ}
    (hL : ∀ x : ℝ, L x = Real.log ‖F ((x : ℂ) + (z.im : ℂ) * Complex.I)‖) :
    HasDerivAt L (deriv F z / F z).re z.re := by
  have e : L = fun x : ℝ => Real.log ‖F ((x : ℂ) + (z.im : ℂ) * Complex.I)‖ := funext hL
  have hz : ((z.re : ℝ) : ℂ) + (z.im : ℂ) * Complex.I = z := Complex.re_add_im z
  have h1 : HasDerivAt F (deriv F z) (((z.re : ℝ) : ℂ) + (z.im : ℂ) * Complex.I) := by
    rw [hz]
    exact hF.hasDerivAt
  have h2 : HasDerivAt (fun w : ℂ => F (w + (z.im : ℂ) * Complex.I)) (deriv F z) ((z.re : ℝ) : ℂ) :=
    HasDerivAt.comp_add_const _ _ h1
  have h3 : HasDerivAt (fun x : ℝ => F ((x : ℂ) + (z.im : ℂ) * Complex.I)) (deriv F z) z.re :=
    h2.comp_ofReal
  have h4 := lip_log_norm h3 (by
    show F (((z.re : ℝ) : ℂ) + (z.im : ℂ) * Complex.I) ≠ 0
    rw [hz]
    exact h0)
  have h5 : (deriv F z / F (((z.re : ℝ) : ℂ) + (z.im : ℂ) * Complex.I)).re = (deriv F z / F z).re := by
    rw [hz]
  rw [← h5, e]
  exact h4

private theorem lip_isOpen : IsOpen {z : ℂ | 0 < z.re} :=
  isOpen_lt continuous_const Complex.continuous_re

private theorem lip_mem {z : ℂ} (hz : 0 < z.re) : z ∈ {z : ℂ | 0 < z.re} := by
  first
    | exact hz
    | simpa using hz

/-- The bounds of Theorems 3.2 and 3.4 hold for the real part of `Φ' / Φ` at every complex width `z`, `Re z > 0`. -/
theorem re_logDeriv_bounds (h₁ : IsContraction R₁) (h₂ : IsContraction R₂) (hκ : ∀ j, 0 < κ j)
    (hs : ∀ x : ℝ, 0 < x → Summable fun j => Real.exp (-(κ j * x))) {z : ℂ} (hz : 0 < z.re) :
    fredholmDet (roundTripC (fun j => Complex.exp (-(κ j * z))) R₁ R₂) ≠ 0 ∧
    -∑' j, mixedPressure (z.re / 2) (κ j) ≤
      (deriv (fun w : ℂ => fredholmDet (roundTripC (fun j => Complex.exp (-(κ j * w))) R₁ R₂)) z /
        fredholmDet (roundTripC (fun j => Complex.exp (-(κ j * z))) R₁ R₂)).re ∧
      (deriv (fun w : ℂ => fredholmDet (roundTripC (fun j => Complex.exp (-(κ j * w))) R₁ R₂)) z /
        fredholmDet (roundTripC (fun j => Complex.exp (-(κ j * z))) R₁ R₂)).re ≤ ∑' j, mirrorPressure z.re (κ j) := by
  obtain ⟨S₁, S₂, hS₁, hS₂, hS⟩ := lip_shift h₁ h₂ κ z.im
  have hz' : ((z.re : ℝ) : ℂ) + (z.im : ℂ) * Complex.I = z := Complex.re_add_im z
  have hne : fredholmDet (roundTripC (fun j => Complex.exp (-(κ j * z))) R₁ R₂) ≠ 0 := by
    have h := hS z.re
    rw [hz'] at h
    rw [h]
    exact fredholmDet_ne_zero hS₁ hS₂ hκ hs hz
  have hF : DifferentiableAt ℂ
      (fun w : ℂ => fredholmDet (roundTripC (fun j => Complex.exp (-(κ j * w))) R₁ R₂)) z :=
    (differentiableOn_fredholmDet h₁ h₂ hκ hs).differentiableAt (lip_isOpen.mem_nhds (lip_mem hz))
  have hder := lip_line hF hne (L := logDet κ S₁ S₂)
    (fun x => (congrArg (fun M => Real.log ‖fredholmDet M‖) (hS x)).symm)
  have hb := deriv_logDet_bounds hS₁ hS₂ hκ hs hz
  rw [hder.deriv] at hb
  exact ⟨hne, hb⟩

/-- For a real width the derivative of `logDet` is `Re (Φ' / Φ)`. -/
private theorem lip_deriv_real (h₁ : IsContraction R₁) (h₂ : IsContraction R₂) (hκ : ∀ j, 0 < κ j)
    (hs : ∀ x : ℝ, 0 < x → Summable fun j => Real.exp (-(κ j * x))) {x : ℝ} (hx : 0 < x) :
    deriv (logDet κ R₁ R₂) x =
      (deriv (fun w : ℂ => fredholmDet (roundTripC (fun j => Complex.exp (-(κ j * w))) R₁ R₂)) (x : ℂ) /
        fredholmDet (roundTripC (fun j => Complex.exp (-(κ j * (x : ℂ)))) R₁ R₂)).re := by
  have hx' : 0 < (x : ℂ).re := by
    rw [Complex.ofReal_re]
    exact hx
  have hne := (re_logDeriv_bounds h₁ h₂ hκ hs hx').1
  have hF : DifferentiableAt ℂ
      (fun w : ℂ => fredholmDet (roundTripC (fun j => Complex.exp (-(κ j * w))) R₁ R₂)) (x : ℂ) :=
    (differentiableOn_fredholmDet h₁ h₂ hκ hs).differentiableAt (lip_isOpen.mem_nhds (lip_mem hx'))
  have hL : ∀ y : ℝ, logDet κ R₁ R₂ y = Real.log ‖(fun w : ℂ => fredholmDet (roundTripC (fun j =>
      Complex.exp (-(κ j * w))) R₁ R₂)) ((y : ℂ) + (((x : ℂ).im : ℝ) : ℂ) * Complex.I)‖ := by
    intro y
    have e1 : (fun j => Complex.exp (-((κ j : ℂ) * ((y : ℂ) + (((x : ℂ).im : ℝ) : ℂ) * Complex.I)))) =
        fun j => ((Real.exp (-(κ j * y)) : ℝ) : ℂ) := by
      funext j
      rw [Complex.ofReal_exp, Complex.ofReal_im]
      congr 1
      push_cast
      ring
    have e2 : roundTripC (fun j => Complex.exp (-((κ j : ℂ) * ((y : ℂ) +
        (((x : ℂ).im : ℝ) : ℂ) * Complex.I)))) R₁ R₂ =
        roundTrip (fun j => Real.exp (-(κ j * y))) R₁ R₂ :=
      (congrArg (fun p => roundTripC p R₁ R₂) e1).trans (roundTrip_eq _ R₁ R₂).symm
    exact congrArg (fun M => Real.log ‖fredholmDet M‖) e2.symm
  have hder := lip_line hF hne hL
  rw [Complex.ofReal_re] at hder
  exact hder.deriv

/-! ### Sums of pressures -/

private theorem lip_summable_mirror (hκ : ∀ j, 0 < κ j)
    (hs : ∀ x : ℝ, 0 < x → Summable fun j => Real.exp (-(κ j * x))) {y : ℝ} (hy : 0 < y) :
    Summable fun j => mirrorPressure y (κ j) :=
  Summable.of_nonneg_of_le (fun j => (mirrorPressure_bounds hy (hκ j)).1)
    (fun j => (mirrorPressure_bounds hy (hκ j)).2) ((hs y hy).div_const y)

private theorem lip_summable_mixed (hκ : ∀ j, 0 < κ j)
    (hs : ∀ x : ℝ, 0 < x → Summable fun j => Real.exp (-(κ j * x))) {y : ℝ} (hy : 0 < y) :
    Summable fun j => mixedPressure y (κ j) :=
  Summable.of_nonneg_of_le (fun j => (mixedPressure_bounds hy (hκ j)).1)
    (fun j => (mixedPressure_bounds hy (hκ j)).2) ((hs y hy).div_const y)

private theorem lip_mirror_anti {y y' k : ℝ} (hk : 0 < k) (hy : 0 < y) (hyy : y ≤ y') :
    mirrorPressure y' k ≤ mirrorPressure y k := by
  unfold mirrorPressure
  have h1 : 1 < Real.exp (2 * k * y) := Real.one_lt_exp_iff.mpr (by positivity)
  have h2 : Real.exp (2 * k * y) ≤ Real.exp (2 * k * y') :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hyy (by positivity))
  exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)

private theorem lip_mixed_anti {y y' k : ℝ} (hk : 0 < k) (hyy : y ≤ y') :
    mixedPressure y' k ≤ mixedPressure y k := by
  unfold mixedPressure
  have h1 : 0 < Real.exp (2 * k * y) := Real.exp_pos _
  have h2 : Real.exp (2 * k * y) ≤ Real.exp (2 * k * y') :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hyy (by positivity))
  exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)

/-! ### The theorem of Borel and Carathéodory -/

private theorem lip_arith1 {d M r : ℝ} (hd : 0 < d) (hM : 0 ≤ M) (hr : 0 ≤ r) (hrd : r ≤ d / 4) :
    2 * M * r / (d / 2 - r) ≤ 8 / d * M * r := by
  have hc : 8 / d * d = 8 := div_mul_cancel₀ 8 hd.ne'
  have hc0 : 0 < 8 / d := div_pos (by norm_num) hd
  have h1 : 8 / d * r ≤ 2 := by
    have := mul_le_mul_of_nonneg_left hrd hc0.le
    linarith
  have h2 : 0 ≤ M * r * (2 - 8 / d * r) := mul_nonneg (mul_nonneg hM hr) (by linarith)
  have h3 : 8 / d * M * r * (d / 2 - r) = M * r * (8 / d * d / 2 - 8 / d * r) := by ring
  rw [div_le_iff₀ (by linarith), h3, hc]
  linarith

private theorem lip_arith2 {d M r ε : ℝ} (hd : 0 < d) (hε : 0 < ε) (hrd : r ≤ d / 4) :
    8 / d * (M + ε / 2) * r ≤ 8 / d * M * r + ε := by
  have hc : 8 / d * d = 8 := div_mul_cancel₀ 8 hd.ne'
  have hc0 : 0 < 8 / d := div_pos (by norm_num) hd
  have h1 : 8 / d * r ≤ 2 := by
    have := mul_le_mul_of_nonneg_left hrd hc0.le
    linarith
  have h2 : 8 / d * r * (ε / 2) ≤ 2 * (ε / 2) := mul_le_mul_of_nonneg_right h1 (by linarith)
  have h3 : 8 / d * (M + ε / 2) * r = 8 / d * M * r + 8 / d * r * (ε / 2) := by ring
  rw [h3]
  linarith

private theorem lip_borel {h : ℂ → ℂ} {d M : ℝ} (hd : 0 < d) (hM : 0 ≤ M)
    (hh : DifferentiableOn ℂ h (Metric.ball (d : ℂ) (d / 2)))
    (hb : ∀ z ∈ Metric.ball (d : ℂ) (d / 2), (h z).re - (h (d : ℂ)).re ≤ M)
    {x : ℝ} (hx : |x - d| ≤ d / 4) :
    |(h (x : ℂ)).re - (h (d : ℂ)).re| ≤ 8 / d * M * |x - d| := by
  have hmem : ∀ ζ ∈ Metric.ball (0 : ℂ) (d / 2), (d : ℂ) + ζ ∈ Metric.ball (d : ℂ) (d / 2) := by
    intro ζ hζ
    rw [mem_ball_zero_iff] at hζ
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hζ
  have hf : DifferentiableOn ℂ (fun ζ : ℂ => h ((d : ℂ) + ζ) - h (d : ℂ)) (Metric.ball 0 (d / 2)) := by
    have h1 : DifferentiableOn ℂ (fun ζ : ℂ => (d : ℂ) + ζ) (Metric.ball 0 (d / 2)) := by
      fun_prop
    exact (DifferentiableOn.fun_comp hh h1 hmem).sub_const _
  have hn : ‖((x - d : ℝ) : ℂ)‖ = |x - d| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hζ : ((x - d : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) (d / 2) := by
    rw [mem_ball_zero_iff, hn]
    linarith
  have hxd : (d : ℂ) + ((x - d : ℝ) : ℂ) = (x : ℂ) := by
    push_cast
    ring
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hM' : 0 < M + ε / 2 := by linarith
  have hmaps : Set.MapsTo (fun ζ : ℂ => h ((d : ℂ) + ζ) - h (d : ℂ)) (Metric.ball 0 (d / 2))
      {z | z.re ≤ M + ε / 2} := by
    intro ζ hζ
    have h1 := hb _ (hmem ζ hζ)
    have h2 : (h ((d : ℂ) + ζ) - h (d : ℂ)).re ≤ M + ε / 2 := by
      rw [Complex.sub_re]
      linarith
    first
      | exact h2
      | simpa using h2
  have hbc := Complex.borelCaratheodory_zero hM' hf hmaps (by linarith) hζ
    (show h ((d : ℂ) + 0) - h (d : ℂ) = 0 by rw [add_zero, sub_self])
  have hbc' : ‖h (x : ℂ) - h (d : ℂ)‖ ≤ 2 * (M + ε / 2) * |x - d| / (d / 2 - |x - d|) := by
    rw [hn] at hbc
    rw [← hxd]
    exact hbc
  calc |(h (x : ℂ)).re - (h (d : ℂ)).re| = |(h (x : ℂ) - h (d : ℂ)).re| := by rw [Complex.sub_re]
    _ ≤ ‖h (x : ℂ) - h (d : ℂ)‖ := Complex.abs_re_le_norm _
    _ ≤ 2 * (M + ε / 2) * |x - d| / (d / 2 - |x - d|) := hbc'
    _ ≤ 8 / d * (M + ε / 2) * |x - d| := lip_arith1 hd hM'.le (abs_nonneg _) hx
    _ ≤ 8 / d * M * |x - d| + ε := lip_arith2 hd hε hx

private theorem lip_ball_re {d : ℝ} {z : ℂ} (hz : z ∈ Metric.ball (d : ℂ) (d / 2)) : d / 2 < z.re := by
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have h1 : |(z - (d : ℂ)).re| ≤ ‖z - (d : ℂ)‖ := Complex.abs_re_le_norm _
  rw [Complex.sub_re, Complex.ofReal_re] at h1
  have h2 := neg_abs_le (z.re - d)
  linarith

theorem deriv_logDet_lipschitz (h₁ : IsContraction R₁) (h₂ : IsContraction R₂) (hκ : ∀ j, 0 < κ j)
    (hs : ∀ x : ℝ, 0 < x → Summable fun j => Real.exp (-(κ j * x))) (hd : 0 < d) {x : ℝ} (hx : |x - d| ≤ d / 4) :
    |deriv (logDet κ R₁ R₂) x - deriv (logDet κ R₁ R₂) d| ≤
      8 / d * (∑' j, (mirrorPressure (d / 2) (κ j) + mixedPressure (d / 4) (κ j))) * |x - d| := by
  have hx0 : 0 < x := by
    have := neg_abs_le (x - d)
    linarith
  have hd2 : 0 < d / 2 := by linarith
  have hd4 : 0 < d / 4 := by linarith
  have hsub : ∀ z ∈ Metric.ball (d : ℂ) (d / 2), 0 < z.re := fun z hz => hd2.trans (lip_ball_re hz)
  have hF := differentiableOn_fredholmDet h₁ h₂ hκ hs
  have hF' := hF.deriv lip_isOpen
  have hh : DifferentiableOn ℂ (fun z : ℂ =>
      deriv (fun w : ℂ => fredholmDet (roundTripC (fun j => Complex.exp (-(κ j * w))) R₁ R₂)) z /
        fredholmDet (roundTripC (fun j => Complex.exp (-(κ j * z))) R₁ R₂))
      (Metric.ball (d : ℂ) (d / 2)) :=
    (hF'.div hF fun z hz => (re_logDeriv_bounds h₁ h₂ hκ hs (z := z) (by
      first
        | exact hz
        | simpa using hz)).1).mono fun z hz => lip_mem (hsub z hz)
  have hm := lip_summable_mirror hκ hs hd2
  have hx4 := lip_summable_mixed hκ hs hd4
  have hM : 0 ≤ ∑' j, (mirrorPressure (d / 2) (κ j) + mixedPressure (d / 4) (κ j)) :=
    tsum_nonneg fun j => add_nonneg (mirrorPressure_bounds hd2 (hκ j)).1 (mixedPressure_bounds hd4 (hκ j)).1
  have hadd : ∑' j, (mirrorPressure (d / 2) (κ j) + mixedPressure (d / 4) (κ j)) =
      ∑' j, mirrorPressure (d / 2) (κ j) + ∑' j, mixedPressure (d / 4) (κ j) := hm.tsum_add hx4
  have hdre : 0 < (d : ℂ).re := by
    rw [Complex.ofReal_re]
    exact hd
  have hlow := (re_logDeriv_bounds h₁ h₂ hκ hs hdre).2.1
  rw [Complex.ofReal_re] at hlow
  have hmix : ∑' j, mixedPressure (d / 2) (κ j) ≤ ∑' j, mixedPressure (d / 4) (κ j) :=
    (lip_summable_mixed hκ hs hd2).tsum_le_tsum
      (fun j => lip_mixed_anti (hκ j) (by linarith)) hx4
  have key := lip_borel hd hM hh (fun z hz => by
    have hz0 := hsub z hz
    have hup := (re_logDeriv_bounds h₁ h₂ hκ hs hz0).2.2
    have hmir : ∑' j, mirrorPressure z.re (κ j) ≤ ∑' j, mirrorPressure (d / 2) (κ j) :=
      (lip_summable_mirror hκ hs hz0).tsum_le_tsum
        (fun j => lip_mirror_anti (hκ j) hd2 (lip_ball_re hz).le) hm
    refine (sub_le_sub hup hlow).trans ?_
    rw [hadd]
    linarith) hx
  rw [lip_deriv_real h₁ h₂ hκ hs hx0, lip_deriv_real h₁ h₂ hκ hs hd]
  exact key

end CasimirCeiling
