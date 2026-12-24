-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CasimirCeiling.Proofs.Pairs

/-!
# Two exchanged waves

The example after Corollary 3.7: `R₁ = -R₂ = (0 1; 1 0)`. Here are its determinant and its
repulsive pressure. The comparison with the limits of Theorem 3.4 and Proposition 3.5 is not proved here.
-/

@[expose] public section

open Matrix

namespace CasimirCeiling

/-- `Re ln det (1 - P R₁ P R₂) = 2 ln (1 + e^{-(κ₁ + κ₂) d})` for two mirrors that exchange two waves. -/
theorem exchange_logDet (κ : Fin 2 → ℝ) (d : ℝ) :
    finiteLogDet κ !![0, 1; 1, 0] (-!![0, 1; 1, 0]) d = 2 * Real.log (1 + Real.exp (-((κ 0 + κ 1) * d))) := by
  have e : Real.exp (-((κ 0 + κ 1) * d)) = Real.exp (-(κ 0 * d)) * Real.exp (-(κ 1 * d)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hd : (1 - diagonal (fun j => (Real.exp (-(κ j * d)) : ℂ)) * !![0, 1; 1, 0] *
      (diagonal (fun j => (Real.exp (-(κ j * d)) : ℂ)) * (-!![0, 1; 1, 0]))).det =
      (((1 + Real.exp (-((κ 0 + κ 1) * d))) ^ 2 : ℝ) : ℂ) := by
    rw [e, det_fin_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply]
    ring
  have hp : 0 < 1 + Real.exp (-((κ 0 + κ 1) * d)) := by positivity
  rw [finiteLogDet, hd, Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.log_pow]
  norm_num

/-- The repulsive pressure of the two exchanged waves is `2 (κ₁ + κ₂) / (e^{(κ₁ + κ₂) d} + 1)`. -/
theorem hasDerivAt_exchange (κ : Fin 2 → ℝ) (d : ℝ) :
    HasDerivAt (finiteLogDet κ !![0, 1; 1, 0] (-!![0, 1; 1, 0]))
      (-(2 * (κ 0 + κ 1) / (Real.exp ((κ 0 + κ 1) * d) + 1))) d := by
  have h0 : finiteLogDet κ !![0, 1; 1, 0] (-!![0, 1; 1, 0]) =
      fun x => 2 * Real.log (1 + Real.exp (-((κ 0 + κ 1) * x))) := funext (exchange_logDet κ)
  rw [h0]
  have h1 : HasDerivAt (fun x : ℝ => -((κ 0 + κ 1) * x)) (-((κ 0 + κ 1) * 1)) d :=
    ((hasDerivAt_id d).const_mul _).neg
  have hp : 1 + Real.exp (-((κ 0 + κ 1) * d)) ≠ 0 := by positivity
  refine (((h1.exp.const_add 1).log hp).const_mul 2).congr_deriv ?_
  have h2 : Real.exp ((κ 0 + κ 1) * d) ≠ 0 := (Real.exp_pos _).ne'
  have h3 : Real.exp ((κ 0 + κ 1) * d) + 1 ≠ 0 := by positivity
  rw [Real.exp_neg] at hp ⊢
  field_simp

end CasimirCeiling
