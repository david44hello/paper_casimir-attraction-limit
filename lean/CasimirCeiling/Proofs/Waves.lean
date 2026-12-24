-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CasimirCeiling.Proofs.Pairs
public import CasimirCeiling.Proofs.Fredholm

/-!
# All waves at one frequency and one Bloch vector

The limits of Theorems 3.1, 3.2, 3.4 and Proposition 3.5 for `ln |det (1 - P R₁ P R₂)|` with infinitely many waves, and a bound
for the change of its derivative.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set

namespace CasimirCeiling

section Single
variable {d κ : ℝ}

private theorem exp_two (κ d : ℝ) : Real.exp (-(2 * κ * d)) = Real.exp (-(κ * d)) ^ 2 := by
  rw [sq, ← Real.exp_add]
  congr 1
  ring

private theorem exp_mul_exp (κ d : ℝ) : Real.exp (-(2 * κ * d)) * Real.exp (2 * κ * d) = 1 := by
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

private theorem exp_small (hd : 0 < d) (hκ : 0 < κ) : Real.exp (-(2 * κ * d)) < 1 := by
  have h : 0 < 2 * κ * d := by positivity
  exact Real.exp_lt_one_iff.2 (neg_lt_zero.2 h)

private theorem exp_large (hd : 0 < d) (hκ : 0 < κ) : 1 < Real.exp (2 * κ * d) := by
  have h : 0 < 2 * κ * d := by positivity
  exact Real.one_lt_exp_iff.2 h

private theorem hasDerivAt_exp_aux (d κ : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (-(2 * κ * x))) (Real.exp (-(2 * κ * d)) * -(2 * κ)) d := by
  have e : (fun x : ℝ => -(2 * κ * x)) = fun x : ℝ => -(2 * κ) * x := by
    funext x
    ring
  have h : HasDerivAt (fun x : ℝ => -(2 * κ * x)) (-(2 * κ)) d := by
    rw [e]
    exact ((hasDerivAt_id' d).const_mul (-(2 * κ))).congr_deriv (mul_one _)
  exact h.exp

theorem hasDerivAt_mirrorEnergy (hd : 0 < d) (hκ : 0 < κ) :
    HasDerivAt (fun x => mirrorEnergy x κ) (mirrorPressure d κ) d := by
  have hE := exp_small hd hκ
  have hF := exp_large hd hκ
  have hEF := exp_mul_exp κ d
  have h1 : 1 - Real.exp (-(2 * κ * d)) ≠ 0 := by linarith
  have h2 : Real.exp (2 * κ * d) - 1 ≠ 0 := by linarith
  have h3 : HasDerivAt (fun x : ℝ => 1 - Real.exp (-(2 * κ * x)))
      (-(Real.exp (-(2 * κ * d)) * -(2 * κ))) d := (hasDerivAt_exp_aux d κ).const_sub 1
  have e : -(Real.exp (-(2 * κ * d)) * -(2 * κ)) / (1 - Real.exp (-(2 * κ * d))) =
      2 * κ / (Real.exp (2 * κ * d) - 1) := by
    rw [div_eq_div_iff h1 h2]
    linear_combination (2 * κ) * hEF
  exact (h3.log h1).congr_deriv e

theorem hasDerivAt_mixedEnergy (d κ : ℝ) :
    HasDerivAt (fun x => mixedEnergy x κ) (-mixedPressure d κ) d := by
  have hE := Real.exp_pos (-(2 * κ * d))
  have hF := Real.exp_pos (2 * κ * d)
  have hEF := exp_mul_exp κ d
  have h1 : 1 + Real.exp (-(2 * κ * d)) ≠ 0 := by linarith
  have h2 : Real.exp (2 * κ * d) + 1 ≠ 0 := by linarith
  have h3 : HasDerivAt (fun x : ℝ => 1 + Real.exp (-(2 * κ * x)))
      (Real.exp (-(2 * κ * d)) * -(2 * κ)) d := (hasDerivAt_exp_aux d κ).const_add 1
  have e : Real.exp (-(2 * κ * d)) * -(2 * κ) / (1 + Real.exp (-(2 * κ * d))) =
      -(2 * κ / (Real.exp (2 * κ * d) + 1)) := by
    rw [← neg_div, div_eq_div_iff h1 h2]
    linear_combination (-(2 * κ)) * hEF
  exact (h3.log h1).congr_deriv e

theorem mirrorPressure_bounds (hd : 0 < d) (hκ : 0 < κ) :
    0 ≤ mirrorPressure d κ ∧ mirrorPressure d κ ≤ Real.exp (-(κ * d)) / d := by
  have hF : 0 < Real.exp (2 * κ * d) - 1 := by linarith [exp_large hd hκ]
  have hq : Real.exp (2 * κ * d) = Real.exp (κ * d) * Real.exp (κ * d) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hpq : Real.exp (-(κ * d)) * Real.exp (κ * d) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hs : κ * d ≤ (Real.exp (κ * d) - Real.exp (-(κ * d))) / 2 := by
    rw [← Real.sinh_eq]
    exact Real.self_le_sinh_iff.2 (mul_pos hκ hd).le
  unfold mirrorPressure
  refine ⟨div_nonneg (by linarith) hF.le, ?_⟩
  rw [div_le_div_iff₀ hF hd]
  have e : Real.exp (-(κ * d)) * (Real.exp (2 * κ * d) - 1) =
      Real.exp (κ * d) - Real.exp (-(κ * d)) := by
    rw [hq]
    linear_combination Real.exp (κ * d) * hpq
  rw [e]
  linarith

theorem mixedPressure_bounds (hd : 0 < d) (hκ : 0 < κ) :
    0 ≤ mixedPressure d κ ∧ mixedPressure d κ ≤ Real.exp (-(κ * d)) / d := by
  have hF : 0 < Real.exp (2 * κ * d) - 1 := by linarith [exp_large hd hκ]
  have h2 : (0 : ℝ) ≤ 2 * κ := by linarith
  have h : mixedPressure d κ ≤ mirrorPressure d κ := by
    unfold mixedPressure mirrorPressure
    exact div_le_div_of_nonneg_left h2 hF (by linarith)
  refine ⟨?_, h.trans (mirrorPressure_bounds hd hκ).2⟩
  unfold mixedPressure
  exact div_nonneg h2 (by linarith)

theorem mixedEnergy_bounds (hd : 0 < d) (hκ : 0 < κ) :
    0 ≤ mixedEnergy d κ ∧ mixedEnergy d κ ≤ Real.exp (-(κ * d)) := by
  have hE := Real.exp_pos (-(2 * κ * d))
  have hp := Real.exp_pos (-(κ * d))
  have hp1 : Real.exp (-(κ * d)) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos hκ hd))
  have h2 := exp_two κ d
  have h3 := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.exp (-(2 * κ * d)) by linarith)
  unfold mixedEnergy
  refine ⟨Real.log_nonneg (by linarith), ?_⟩
  have h4 : Real.exp (-(2 * κ * d)) ≤ Real.exp (-(κ * d)) := by
    rw [h2]
    nlinarith
  linarith

/-- `e^{-2κd} ≤ -ln (1 - e^{-2κd})`, and `-κ ln (1 - e^{-2κd}) ≤ e^{-κd} / (2d)`. -/
theorem mirrorEnergy_bounds (hd : 0 < d) (hκ : 0 < κ) :
    Real.exp (-(2 * κ * d)) ≤ -mirrorEnergy d κ ∧ -mirrorEnergy d κ * κ ≤ Real.exp (-(κ * d)) / (2 * d) := by
  have hE := exp_small hd hκ
  have hF := exp_large hd hκ
  have hEF := exp_mul_exp κ d
  have h1 : 0 < 1 - Real.exp (-(2 * κ * d)) := by linarith
  have h2 : Real.exp (2 * κ * d) - 1 ≠ 0 := by linarith
  have hu := Real.log_le_sub_one_of_pos h1
  have hl := Real.one_sub_inv_le_log_of_pos h1
  have hinv : (1 - Real.exp (-(2 * κ * d)))⁻¹ = 1 + (Real.exp (2 * κ * d) - 1)⁻¹ := by
    apply inv_eq_of_mul_eq_one_right
    have h3 := mul_inv_cancel₀ h2
    linear_combination Real.exp (-(2 * κ * d)) * h3 - (Real.exp (2 * κ * d) - 1)⁻¹ * hEF
  rw [hinv] at hl
  have hP : mirrorPressure d κ = 2 * κ * (Real.exp (2 * κ * d) - 1)⁻¹ := by
    unfold mirrorPressure
    rw [div_eq_mul_inv]
  have hb := (mirrorPressure_bounds hd hκ).2
  unfold mirrorEnergy
  refine ⟨by linarith, ?_⟩
  have e : Real.exp (-(κ * d)) / (2 * d) = Real.exp (-(κ * d)) / d / 2 := by
    rw [div_div, mul_comm d 2]
  have h4 : -Real.log (1 - Real.exp (-(2 * κ * d))) * κ ≤ (Real.exp (2 * κ * d) - 1)⁻¹ * κ :=
    mul_le_mul_of_nonneg_right (by linarith) hκ.le
  rw [e]
  linarith

theorem mixedEnergy_le_neg_mirrorEnergy (hd : 0 < d) (hκ : 0 < κ) : mixedEnergy d κ ≤ -mirrorEnergy d κ := by
  have h0 := Real.exp_pos (-(2 * κ * d))
  have hE := exp_small hd hκ
  have h1 : 0 < 1 + Real.exp (-(2 * κ * d)) := by linarith
  have h2 : 0 < 1 - Real.exp (-(2 * κ * d)) := by linarith
  have h3 := Real.log_mul h1.ne' h2.ne'
  have h4 : Real.log ((1 + Real.exp (-(2 * κ * d))) * (1 - Real.exp (-(2 * κ * d)))) ≤ 0 :=
    Real.log_nonpos (mul_pos h1 h2).le (by nlinarith [mul_pos h0 h0])
  unfold mixedEnergy mirrorEnergy
  linarith

private theorem bound_half (hd : 0 < d) (hκ : 0 < κ) :
    Real.exp (-(κ * d)) / d ≤ Real.exp (-(κ * (d / 2))) / (d / 2) := by
  have h : κ * (d / 2) ≤ κ * d := mul_le_mul_of_nonneg_left (by linarith) hκ.le
  exact div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (neg_le_neg h)) (by linarith) (by linarith)

private theorem hasDerivAt_mixedEnergy_half (x κ : ℝ) :
    HasDerivAt (fun y => 2 * mixedEnergy (y / 2) κ) (-mixedPressure (x / 2) κ) x := by
  have h : HasDerivAt (fun y : ℝ => y / 2) (1 / 2) x := (hasDerivAt_id' x).div_const 2
  have h2 : HasDerivAt (fun y => mixedEnergy (y / 2) κ) (-mixedPressure (x / 2) κ * (1 / 2)) x :=
    HasDerivAt.comp (h₂ := fun y => mixedEnergy y κ) (h := fun y : ℝ => y / 2) x
      (hasDerivAt_mixedEnergy (x / 2) κ) h
  exact (h2.const_mul 2).congr_deriv (by ring)

end Single

section Many
variable {ι : Type*} {κ : ι → ℝ} {d : ℝ}

theorem summable_mirrorEnergy (hκ : ∀ j, 0 < κ j) (hs : ∀ x : ℝ, 0 < x → Summable fun j => Real.exp (-(κ j * x)))
    (hd : 0 < d) : Summable fun j => mirrorEnergy d (κ j) := by
  have e : ∀ j, κ j * (2 * d) = 2 * κ j * d := fun j => by ring
  have h0 : Summable fun j => Real.exp (-(2 * κ j * d)) := by
    simpa only [e] using hs (2 * d) (by linarith)
  have h1 : Summable fun j => -Real.exp (-(2 * κ j * d)) := h0.neg
  have h2 := Real.summable_log_one_add_of_summable h1
  have e2 : (fun j => mirrorEnergy d (κ j)) = fun j => Real.log (1 + -Real.exp (-(2 * κ j * d))) := by
    funext j
    unfold mirrorEnergy
    rw [sub_eq_add_neg]
  rw [e2]
  exact h2

private theorem summable_mixedEnergy (hκ : ∀ j, 0 < κ j)
    (hs : ∀ x : ℝ, 0 < x → Summable fun j => Real.exp (-(κ j * x)))
    (hd : 0 < d) : Summable fun j => mixedEnergy d (κ j) :=
  Summable.of_nonneg_of_le (fun j => (mixedEnergy_bounds hd (hκ j)).1)
    (fun j => (mixedEnergy_bounds hd (hκ j)).2) (hs d hd)

private theorem tendsto_sum_atTop {f : ι → ℝ} (hf : Summable f) :
    Tendsto (fun S : Finset ι => ∑ j ∈ S, f j) atTop (𝓝 (∑' j, f j)) := by
  apply Summable.hasSum
  exact hf

variable {R₁ R₂ : Amp ι →ₗ[ℂ] Amp ι}

private theorem tendsto_norm_det [DecidableEq ι] (h₁ : IsContraction R₁) (h₂ : IsContraction R₂)
    (hκ : ∀ j, 0 < κ j) (hs : ∀ x : ℝ, 0 < x → Summable fun j => Real.exp (-(κ j * x))) (hd : 0 < d) :
    Tendsto (fun S : Finset ι =>
      ‖(1 - Matrix.diagonal (fun j : S => (Real.exp (-(κ j * d)) : ℂ)) * sect R₁ S *
        (Matrix.diagonal (fun j : S => (Real.exp (-(κ j * d)) : ℂ)) * sect R₂ S)).det‖) atTop
      (𝓝 ‖fredholmDet (roundTrip (fun j => Real.exp (-(κ j * d))) R₁ R₂)‖) := by
  have hn : ∀ j, ‖((Real.exp (-(κ j * d)) : ℝ) : ℂ)‖ = Real.exp (-(κ j * d)) := fun j => by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hp : ∀ j, ‖((Real.exp (-(κ j * d)) : ℝ) : ℂ)‖ ≤ 1 := fun j => by
    rw [hn j]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_pos (hκ j) hd).le)
  have hsum : Summable fun j => ‖((Real.exp (-(κ j * d)) : ℝ) : ℂ)‖ := by
    have e : (fun j => ‖((Real.exp (-(κ j * d)) : ℝ) : ℂ)‖) = fun j => Real.exp (-(κ j * d)) := funext hn
    rw [e]
    exact hs d hd
  rw [roundTrip_eq]
  exact (tendsto_finite_det h₁ h₂ (p := fun j => ((Real.exp (-(κ j * d)) : ℝ) : ℂ)) hp hsum).norm

private theorem finite_bounds [DecidableEq ι] (h₁ : IsContraction R₁) (h₂ : IsContraction R₂)
    (hκ : ∀ j, 0 < κ j) (hd : 0 < d) (S : Finset ι) :
    Real.exp (∑ j ∈ S, mirrorEnergy d (κ j)) ≤
        ‖(1 - Matrix.diagonal (fun j : S => (Real.exp (-(κ j * d)) : ℂ)) * sect R₁ S *
          (Matrix.diagonal (fun j : S => (Real.exp (-(κ j * d)) : ℂ)) * sect R₂ S)).det‖ ∧
      ‖(1 - Matrix.diagonal (fun j : S => (Real.exp (-(κ j * d)) : ℂ)) * sect R₁ S *
          (Matrix.diagonal (fun j : S => (Real.exp (-(κ j * d)) : ℂ)) * sect R₂ S)).det‖ ≤
        Real.exp (∑ j ∈ S, mixedEnergy d (κ j)) := by
  have h := finite_energy (n := S) (p := fun j : S => Real.exp (-(κ j * d)))
    (fun j => (Real.exp_pos _).le)
    (fun j => Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos (hκ j) hd)))
    (sect_contraction h₁ S) (sect_contraction h₂ S)
  have a1 : ∏ j : S, (1 - Real.exp (-(κ j * d)) ^ 2) = ∏ j ∈ S, (1 - Real.exp (-(κ j * d)) ^ 2) :=
    Finset.prod_coe_sort S (fun j => 1 - Real.exp (-(κ j * d)) ^ 2)
  have a2 : ∏ j : S, (1 + Real.exp (-(κ j * d)) ^ 2) = ∏ j ∈ S, (1 + Real.exp (-(κ j * d)) ^ 2) :=
    Finset.prod_coe_sort S (fun j => 1 + Real.exp (-(κ j * d)) ^ 2)
  have b1 : Real.exp (∑ j ∈ S, mirrorEnergy d (κ j)) = ∏ j ∈ S, (1 - Real.exp (-(κ j * d)) ^ 2) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hE := exp_small hd (hκ j)
    unfold mirrorEnergy
    rw [Real.exp_log (by linarith), exp_two]
  have b2 : Real.exp (∑ j ∈ S, mixedEnergy d (κ j)) = ∏ j ∈ S, (1 + Real.exp (-(κ j * d)) ^ 2) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hE := Real.exp_pos (-(2 * κ j * d))
    unfold mixedEnergy
    rw [Real.exp_log (by linarith), exp_two]
  exact ⟨(b1.trans a1.symm).trans_le h.1, h.2.trans_eq (a2.trans b2.symm)⟩

private theorem norm_bounds (h₁ : IsContraction R₁) (h₂ : IsContraction R₂) (hκ : ∀ j, 0 < κ j)
    (hs : ∀ x : ℝ, 0 < x → Summable fun j => Real.exp (-(κ j * x))) (hd : 0 < d) :
    Real.exp (∑' j, mirrorEnergy d (κ j)) ≤
        ‖fredholmDet (roundTrip (fun j => Real.exp (-(κ j * d))) R₁ R₂)‖ ∧
      ‖fredholmDet (roundTrip (fun j => Real.exp (-(κ j * d))) R₁ R₂)‖ ≤
        Real.exp (∑' j, mixedEnergy d (κ j)) := by
  classical
  have t := tendsto_norm_det h₁ h₂ hκ hs hd
  have t1 : Tendsto (fun S : Finset ι => Real.exp (∑ j ∈ S, mirrorEnergy d (κ j))) atTop
      (𝓝 (Real.exp (∑' j, mirrorEnergy d (κ j)))) :=
    (Real.continuous_exp.tendsto _).comp (tendsto_sum_atTop (summable_mirrorEnergy hκ hs hd))
  have t2 : Tendsto (fun S : Finset ι => Real.exp (∑ j ∈ S, mixedEnergy d (κ j))) atTop
      (𝓝 (Real.exp (∑' j, mixedEnergy d (κ j)))) :=
    (Real.continuous_exp.tendsto _).comp (tendsto_sum_atTop (summable_mixedEnergy hκ hs hd))
  exact ⟨le_of_tendsto_of_tendsto' t1 t fun S => (finite_bounds h₁ h₂ hκ hd S).1,
    le_of_tendsto_of_tendsto' t t2 fun S => (finite_bounds h₁ h₂ hκ hd S).2⟩

theorem fredholmDet_ne_zero (h₁ : IsContraction R₁) (h₂ : IsContraction R₂) (hκ : ∀ j, 0 < κ j)
    (hs : ∀ x : ℝ, 0 < x → Summable fun j => Real.exp (-(κ j * x))) (hd : 0 < d) :
    fredholmDet (roundTrip (fun j => Real.exp (-(κ j * d))) R₁ R₂) ≠ 0 :=
  norm_pos_iff.1 ((Real.exp_pos _).trans_le (norm_bounds h₁ h₂ hκ hs hd).1)

/-- Theorem 3.1 at one frequency and one Bloch vector. -/
theorem logDet_bounds (h₁ : IsContraction R₁) (h₂ : IsContraction R₂) (hκ : ∀ j, 0 < κ j)
    (hs : ∀ x : ℝ, 0 < x → Summable fun j => Real.exp (-(κ j * x))) (hd : 0 < d) :
    ∑' j, mirrorEnergy d (κ j) ≤ logDet κ R₁ R₂ d ∧ logDet κ R₁ R₂ d ≤ ∑' j, mixedEnergy d (κ j) := by
  have h := norm_bounds h₁ h₂ hκ hs hd
  have hpos : 0 < ‖fredholmDet (roundTrip (fun j => Real.exp (-(κ j * d))) R₁ R₂)‖ :=
    (Real.exp_pos _).trans_le h.1
  unfold logDet
  exact ⟨(Real.le_log_iff_exp_le hpos).2 h.1, (Real.log_le_iff_le_exp hpos).2 h.2⟩

theorem logDet_differentiableAt (h₁ : IsContraction R₁) (h₂ : IsContraction R₂) (hκ : ∀ j, 0 < κ j)
    (hs : ∀ x : ℝ, 0 < x → Summable fun j => Real.exp (-(κ j * x))) (hd : 0 < d) :
    DifferentiableAt ℝ (logDet κ R₁ R₂) d := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hmem : (d : ℂ) ∈ {z : ℂ | 0 < z.re} := by
    show 0 < (d : ℂ).re
    rw [Complex.ofReal_re]
    exact hd
  have h := (differentiableOn_fredholmDet h₁ h₂ hκ hs).differentiableAt (hU.mem_nhds hmem)
  have h' := h.hasDerivAt.comp_ofReal
  have e : (fun y : ℝ => fredholmDet (roundTrip (fun j => Real.exp (-(κ j * y))) R₁ R₂)) =
      fun y : ℝ => fredholmDet (roundTripC (fun j => Complex.exp (-(κ j * (y : ℂ)))) R₁ R₂) := by
    funext y
    rw [roundTrip_eq]
    simp only [Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul]
  have hf : DifferentiableAt ℝ
      (fun y : ℝ => fredholmDet (roundTrip (fun j => Real.exp (-(κ j * y))) R₁ R₂)) d := by
    rw [e]
    exact h'.differentiableAt
  have hne := fredholmDet_ne_zero h₁ h₂ hκ hs hd
  have hg : DifferentiableAt ℝ
      (fun y : ℝ => ‖fredholmDet (roundTrip (fun j => Real.exp (-(κ j * y))) R₁ R₂)‖) d :=
    hf.norm ℝ hne
  exact hg.log (norm_ne_zero_iff.2 hne)

private theorem tendsto_finiteLogDet [DecidableEq ι] (h₁ : IsContraction R₁) (h₂ : IsContraction R₂)
    (hκ : ∀ j, 0 < κ j) (hs : ∀ x : ℝ, 0 < x → Summable fun j => Real.exp (-(κ j * x))) (hd : 0 < d) :
    Tendsto (fun S : Finset ι => finiteLogDet (fun j : S => κ j) (sect R₁ S) (sect R₂ S) d) atTop
      (𝓝 (logDet κ R₁ R₂ d)) :=
  (tendsto_norm_det h₁ h₂ hκ hs hd).log (norm_ne_zero_iff.2 (fredholmDet_ne_zero h₁ h₂ hκ hs hd))

/-- A bound for the derivative for finitely many waves holds for all waves. `s = 1` gives upper bounds and
`s = -1` gives lower bounds. -/
private theorem deriv_aux [DecidableEq ι] (h₁ : IsContraction R₁) (h₂ : IsContraction R₂)
    (hκ : ∀ j, 0 < κ j) (hs : ∀ x : ℝ, 0 < x → Summable fun j => Real.exp (-(κ j * x))) (hd : 0 < d)
    (s : ℝ) (G G' : ι → ℝ → ℝ) (hG : ∀ j x, 0 < x → HasDerivAt (G j) (G' j x) x)
    (hb : ∀ j x, 0 < x → |G' j x| ≤ Real.exp (-(κ j * (x / 2))) / (x / 2))
    (hsum : ∀ x, 0 < x → Summable fun j => G j x)
    (hfin : ∀ (S : Finset ι) (x : ℝ), 0 < x →
      ∃ f, HasDerivAt (finiteLogDet (fun j : S => κ j) (sect R₁ S) (sect R₂ S)) f x ∧
        s * (f - ∑ j ∈ S, G' j x) ≤ 0) :
    s * (deriv (logDet κ R₁ R₂) d - ∑' j, G' j d) ≤ 0 := by
  have hanti : ∀ S : Finset ι, AntitoneOn (fun x : ℝ =>
      s * (finiteLogDet (fun j : S => κ j) (sect R₁ S) (sect R₂ S) x - ∑ j ∈ S, G j x)) (Ioi 0) := by
    intro S
    have hD : ∀ x : ℝ, 0 < x → ∃ f', HasDerivAt (fun x : ℝ =>
        s * (finiteLogDet (fun j : S => κ j) (sect R₁ S) (sect R₂ S) x - ∑ j ∈ S, G j x)) f' x ∧
          f' ≤ 0 := by
      intro x hx
      obtain ⟨f, hf, hle⟩ := hfin S x hx
      have hS : HasDerivAt (fun y : ℝ => ∑ j ∈ S, G j y) (∑ j ∈ S, G' j x) x :=
        HasDerivAt.fun_sum fun j _ => hG j x hx
      exact ⟨s * (f - ∑ j ∈ S, G' j x), (hf.sub hS).const_mul s, hle⟩
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨f', h, _⟩ := hD x hx
      exact h.continuousAt.continuousWithinAt
    · rw [interior_Ioi] at hx
      obtain ⟨f', h, _⟩ := hD x hx
      exact h.differentiableAt.differentiableWithinAt
    · rw [interior_Ioi] at hx
      obtain ⟨f', h, h0⟩ := hD x hx
      rw [h.deriv]
      exact h0
  have hlim : ∀ x : ℝ, 0 < x → Tendsto (fun S : Finset ι =>
      s * (finiteLogDet (fun j : S => κ j) (sect R₁ S) (sect R₂ S) x - ∑ j ∈ S, G j x)) atTop
      (𝓝 (s * (logDet κ R₁ R₂ x - ∑' j, G j x))) := fun x hx =>
    ((tendsto_finiteLogDet h₁ h₂ hκ hs hx).sub (tendsto_sum_atTop (hsum x hx))).const_mul s
  have hA : AntitoneOn (fun x : ℝ => s * (logDet κ R₁ R₂ x - ∑' j, G j x)) (Ioi 0) :=
    fun x hx y hy hxy =>
      le_of_tendsto_of_tendsto' (hlim y hy) (hlim x hx) fun S => hanti S hx hy hxy
  have hd4 : 0 < d / 4 := by linarith
  have hu : Summable fun j => Real.exp (-(κ j * (d / 4))) / (d / 4) := (hs (d / 4) hd4).div_const _
  have hmem : d ∈ Ioi (d / 2) := Set.mem_Ioi.2 (by linarith)
  have hpos : ∀ y ∈ Ioi (d / 2), 0 < y := fun y hy => by
    have h := Set.mem_Ioi.1 hy
    linarith
  have hbd : ∀ (j : ι) (y : ℝ), y ∈ Ioi (d / 2) →
      ‖G' j y‖ ≤ Real.exp (-(κ j * (d / 4))) / (d / 4) := by
    intro j y hy
    have hy' := Set.mem_Ioi.1 hy
    rw [Real.norm_eq_abs]
    refine (hb j y (hpos y hy)).trans ?_
    have h : κ j * (d / 4) ≤ κ j * (y / 2) := mul_le_mul_of_nonneg_left (by linarith) (hκ j).le
    exact div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (neg_le_neg h)) hd4 (by linarith)
  have hder : HasDerivAt (fun x : ℝ => ∑' j, G j x) (∑' j, G' j d) d :=
    hasDerivAt_tsum_of_isPreconnected (g := G) (g' := G') hu isOpen_Ioi isPreconnected_Ioi
      (fun j y hy => hG j y (hpos y hy)) hbd hmem (hsum d hd) hmem
  have hdD : HasDerivAt (fun x : ℝ => s * (logDet κ R₁ R₂ x - ∑' j, G j x))
      (s * (deriv (logDet κ R₁ R₂) d - ∑' j, G' j d)) d :=
    ((logDet_differentiableAt h₁ h₂ hκ hs hd).hasDerivAt.sub hder).const_mul s
  have h0 : derivWithin (fun x : ℝ => s * (logDet κ R₁ R₂ x - ∑' j, G j x)) (Ioi 0) d ≤ 0 :=
    hA.derivWithin_nonpos
  rw [derivWithin_of_isOpen isOpen_Ioi (Set.mem_Ioi.2 hd), hdD.deriv] at h0
  exact h0

/-- Theorems 3.2 and 3.4 at one frequency and one Bloch vector. -/
theorem deriv_logDet_bounds (h₁ : IsContraction R₁) (h₂ : IsContraction R₂) (hκ : ∀ j, 0 < κ j)
    (hs : ∀ x : ℝ, 0 < x → Summable fun j => Real.exp (-(κ j * x))) (hd : 0 < d) :
    -∑' j, mixedPressure (d / 2) (κ j) ≤ deriv (logDet κ R₁ R₂) d ∧
      deriv (logDet κ R₁ R₂) d ≤ ∑' j, mirrorPressure d (κ j) := by
  classical
  constructor
  · have h : (-1 : ℝ) * (deriv (logDet κ R₁ R₂) d - ∑' j, -mixedPressure (d / 2) (κ j)) ≤ 0 := by
      refine deriv_aux h₁ h₂ hκ hs hd (-1) (fun j x => 2 * mixedEnergy (x / 2) (κ j))
        (fun j x => -mixedPressure (x / 2) (κ j)) (fun j x _ => hasDerivAt_mixedEnergy_half x (κ j))
        (fun j x hx => ?_) (fun x hx => ?_) (fun S x hx => ?_)
      · have hx2 : 0 < x / 2 := by linarith
        have hb := mixedPressure_bounds hx2 (hκ j)
        show |-mixedPressure (x / 2) (κ j)| ≤ _
        rw [abs_neg, abs_of_nonneg hb.1]
        exact hb.2
      · have hx2 : 0 < x / 2 := by linarith
        exact (summable_mixedEnergy hκ hs hx2).mul_left 2
      · obtain ⟨f, hf, _, hl⟩ := finite_pressure (κ := fun j : S => κ j) (fun j => hκ j)
          (sect_contraction h₁ S) (sect_contraction h₂ S) hx
        refine ⟨f, hf, ?_⟩
        have e : ∀ j : S, 2 * κ j / (Real.exp (κ j * x) + 1) = mixedPressure (x / 2) (κ j) := by
          intro j
          have e1 : 2 * κ j * (x / 2) = κ j * x := by ring
          unfold mixedPressure
          rw [e1]
        have e2 : ∑ j : S, 2 * κ j / (Real.exp (κ j * x) + 1) = ∑ j ∈ S, mixedPressure (x / 2) (κ j) :=
          (Finset.sum_congr rfl fun j _ => e j).trans
            (Finset.sum_coe_sort S (fun j => mixedPressure (x / 2) (κ j)))
        have h3 : -∑ j ∈ S, mixedPressure (x / 2) (κ j) ≤ f := (congrArg Neg.neg e2).symm.trans_le hl
        show (-1 : ℝ) * (f - ∑ j ∈ S, -mixedPressure (x / 2) (κ j)) ≤ 0
        rw [Finset.sum_neg_distrib]
        linarith
    rw [tsum_neg] at h
    linarith
  · have h : (1 : ℝ) * (deriv (logDet κ R₁ R₂) d - ∑' j, mirrorPressure d (κ j)) ≤ 0 := by
      refine deriv_aux h₁ h₂ hκ hs hd 1 (fun j x => mirrorEnergy x (κ j))
        (fun j x => mirrorPressure x (κ j)) (fun j x hx => hasDerivAt_mirrorEnergy hx (hκ j))
        (fun j x hx => ?_) (fun x hx => summable_mirrorEnergy hκ hs hx) (fun S x hx => ?_)
      · have hb := mirrorPressure_bounds hx (hκ j)
        show |mirrorPressure x (κ j)| ≤ _
        rw [abs_of_nonneg hb.1]
        exact hb.2.trans (bound_half hx (hκ j))
      · obtain ⟨f, hf, hu, _⟩ := finite_pressure (κ := fun j : S => κ j) (fun j => hκ j)
          (sect_contraction h₁ S) (sect_contraction h₂ S) hx
        refine ⟨f, hf, ?_⟩
        have e2 : ∑ j : S, 2 * κ j / (Real.exp (2 * κ j * x) - 1) = ∑ j ∈ S, mirrorPressure x (κ j) :=
          Finset.sum_coe_sort S (fun j => mirrorPressure x (κ j))
        have h3 : f ≤ ∑ j ∈ S, mirrorPressure x (κ j) := hu.trans_eq e2
        show (1 : ℝ) * (f - ∑ j ∈ S, mirrorPressure x (κ j)) ≤ 0
        linarith
    linarith

/-- Proposition 3.5 at one frequency and one Bloch vector. -/
theorem deriv_logDet_uniform (h₁ : IsContraction R₁) (h₂ : IsContraction R₂) (hκ : ∀ j, 0 < κ j)
    (hs : ∀ x : ℝ, 0 < x → Summable fun j => Real.exp (-(κ j * x))) (hd : 0 < d)
    (hR₁ : ∀ i j, κ i ≠ κ j → entry R₁ i j = 0) (hR₂ : ∀ i j, κ i ≠ κ j → entry R₂ i j = 0) :
    -∑' j, mixedPressure d (κ j) ≤ deriv (logDet κ R₁ R₂) d := by
  classical
  have h : (-1 : ℝ) * (deriv (logDet κ R₁ R₂) d - ∑' j, -mixedPressure d (κ j)) ≤ 0 := by
    refine deriv_aux h₁ h₂ hκ hs hd (-1) (fun j x => mixedEnergy x (κ j))
      (fun j x => -mixedPressure x (κ j)) (fun j x _ => hasDerivAt_mixedEnergy x (κ j))
      (fun j x hx => ?_) (fun x hx => summable_mixedEnergy hκ hs hx) (fun S x hx => ?_)
    · have hb := mixedPressure_bounds hx (hκ j)
      show |-mixedPressure x (κ j)| ≤ _
      rw [abs_neg, abs_of_nonneg hb.1]
      exact hb.2.trans (bound_half hx (hκ j))
    · obtain ⟨f, hf, hl⟩ := finite_uniform (κ := fun j : S => κ j) (fun j => hκ j)
        (sect_contraction h₁ S) (sect_contraction h₂ S)
        (fun i j hij => hR₁ i j hij) (fun i j hij => hR₂ i j hij) hx
      refine ⟨f, hf, ?_⟩
      have e2 : ∑ j : S, 2 * κ j / (Real.exp (2 * κ j * x) + 1) = ∑ j ∈ S, mixedPressure x (κ j) :=
        Finset.sum_coe_sort S (fun j => mixedPressure x (κ j))
      have h3 : -∑ j ∈ S, mixedPressure x (κ j) ≤ f := (congrArg Neg.neg e2).symm.trans_le hl
      show (-1 : ℝ) * (f - ∑ j ∈ S, -mixedPressure x (κ j)) ≤ 0
      rw [Finset.sum_neg_distrib]
      linarith
  rw [tsum_neg] at h
  linarith

end Many

end CasimirCeiling
