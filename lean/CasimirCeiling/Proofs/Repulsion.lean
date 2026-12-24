-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CasimirCeiling.Proofs.Loewner

/-!
# The repulsive pressure for finitely many waves

The core of Theorem 3.4 and Proposition 3.5: for a contraction `W` and `P = diag e^{-κ d}` the derivative of
`ln |det (1 - W P)|` is at least `-∑ κ / (e^{κ d} + 1)`.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace CasimirCeiling

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- If `W` is a contraction, so is `Wᴴ`. -/
theorem contraction_symm {W : Matrix m m ℂ} (hW : (1 - W * Wᴴ).PosSemidef) : (1 - Wᴴ * W).PosSemidef := by
  have h1 : ((1 - Wᴴ * W)ᴴ * (1 - Wᴴ * W)).PosSemidef :=
    Matrix.posSemidef_conjTranspose_mul_self _
  have h2 : (Wᴴ * (1 - W * Wᴴ) * W).PosSemidef := hW.conjTranspose_mul_mul_same W
  have e : (1 - Wᴴ * W)ᴴ * (1 - Wᴴ * W) + Wᴴ * (1 - W * Wᴴ) * W = 1 - Wᴴ * W := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    first
      | (simp only [mul_sub, sub_mul, mul_one, one_mul, mul_assoc]; abel)
      | noncomm_ring
  have h3 := h1.add h2
  rw [e] at h3
  exact h3

theorem contraction_mul {W V : Matrix m m ℂ} (hW : (1 - W * Wᴴ).PosSemidef) (hV : (1 - V * Vᴴ).PosSemidef) :
    (1 - W * V * (W * V)ᴴ).PosSemidef := by
  have h2 : (W * (1 - V * Vᴴ) * Wᴴ).PosSemidef := hV.mul_mul_conjTranspose_same W
  have e : (1 - W * Wᴴ) + W * (1 - V * Vᴴ) * Wᴴ = 1 - W * V * (W * V)ᴴ := by
    rw [Matrix.conjTranspose_mul]
    first
      | (simp only [mul_sub, sub_mul, mul_one, one_mul, mul_assoc]; abel)
      | noncomm_ring
  have h3 := hW.add h2
  rw [e] at h3
  exact h3

private lemma star_dot_self (v : m → ℂ) :
    star v ⬝ᵥ v = ((∑ i, Complex.normSq (v i) : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (Complex.normSq_eq_conj_mul_self (z := v i)).symm

/-- A contraction does not increase the sum of squares. -/
private lemma normSq_mulVec_le {W : Matrix m m ℂ} (hW : (1 - Wᴴ * W).PosSemidef) (v : m → ℂ) :
    ∑ i, Complex.normSq ((W *ᵥ v) i) ≤ ∑ i, Complex.normSq (v i) := by
  have h := hW.dotProduct_mulVec_nonneg v
  have e : star v ⬝ᵥ ((1 - Wᴴ * W) *ᵥ v) = star v ⬝ᵥ v - star (W *ᵥ v) ⬝ᵥ (W *ᵥ v) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Matrix.star_mulVec,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  rw [e, star_dot_self v, star_dot_self (W *ᵥ v), ← Complex.ofReal_sub] at h
  have h' := Complex.zero_le_real.mp h
  linarith

private lemma one_sub_mulVec_eq (W : Matrix m m ℂ) (c v : m → ℂ) :
    (1 - W * diagonal c) *ᵥ v = v - W *ᵥ (fun j => c j * v j) := by
  have e : diagonal c *ᵥ v = fun j => c j * v j :=
    funext fun j => Matrix.mulVec_diagonal c v j
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, e]

theorem det_one_sub_mul_diagonal_ne_zero {W : Matrix m m ℂ} (hW : (1 - Wᴴ * W).PosSemidef) {p : m → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j < 1) : (1 - W * diagonal (fun j => (p j : ℂ))).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hWv : W *ᵥ (fun j => (p j : ℂ) * v j) = v := by
    have e : (1 - W * diagonal (fun j => (p j : ℂ))) *ᵥ v
        = v - W *ᵥ (fun j => (p j : ℂ) * v j) := one_sub_mulVec_eq W _ v
    rw [e] at h
    exact (sub_eq_zero.mp h).symm
  have h1 : ∑ i, Complex.normSq (v i) ≤ ∑ i, Complex.normSq ((p i : ℂ) * v i) := by
    have h2 := normSq_mulVec_le hW (fun j => (p j : ℂ) * v j)
    rw [hWv] at h2
    exact h2
  have hpp : ∀ i, 0 < 1 - p i * p i := by
    intro i
    have h3 : 0 < (1 - p i) * (1 + p i) :=
      mul_pos (by linarith [hp1 i]) (by linarith [hp0 i])
    nlinarith [h3]
  have hN : ∀ i, Complex.normSq ((p i : ℂ) * v i) = p i * p i * Complex.normSq (v i) := by
    intro i
    rw [Complex.normSq_mul, Complex.normSq_ofReal]
  apply hv
  funext j
  by_contra hj
  have hj' : v j ≠ 0 := fun h0 => hj (by simpa using h0)
  have h4 : ∑ i, Complex.normSq ((p i : ℂ) * v i) < ∑ i, Complex.normSq (v i) := by
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
    · rw [hN i]
      nlinarith [mul_nonneg (hpp i).le (Complex.normSq_nonneg (v i))]
    · rw [hN j]
      nlinarith [mul_pos (hpp j) (Complex.normSq_pos.mpr hj')]
  linarith

private lemma mulVec_single_diag (A : Matrix m m ℂ) (a : m) :
    (A *ᵥ (Pi.single a 1 : m → ℂ)) a = A a a := by
  first
    | (rw [Matrix.mulVec_single_one]; rfl)
    | simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- The vector `h = (1 - W P)⁻¹ W e_a` satisfies `W (P h + e_a) = h`. -/
private lemma resolvent_vec {W : Matrix m m ℂ} {c : m → ℂ} (hdet : (1 - W * diagonal c).det ≠ 0)
    (a : m) :
    ∃ h : m → ℂ, W *ᵥ (fun j => c j * h j + (Pi.single a 1 : m → ℂ) j) = h ∧
      h a = ((1 - W * diagonal c)⁻¹ * W) a a := by
  refine ⟨((1 - W * diagonal c)⁻¹ * W) *ᵥ (Pi.single a 1 : m → ℂ), ?_, mulVec_single_diag _ a⟩
  have E1 : (1 - W * diagonal c) *ᵥ (((1 - W * diagonal c)⁻¹ * W) *ᵥ (Pi.single a 1 : m → ℂ))
      = W *ᵥ (Pi.single a 1 : m → ℂ) := by
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mul]
  generalize ((1 - W * diagonal c)⁻¹ * W) *ᵥ (Pi.single a 1 : m → ℂ) = h at E1 ⊢
  rw [one_sub_mulVec_eq] at E1
  have e : (fun j => c j * h j + (Pi.single a 1 : m → ℂ) j)
      = (fun j => c j * h j) + (Pi.single a 1 : m → ℂ) := rfl
  rw [e, Matrix.mulVec_add, ← E1]
  abel

private lemma scalar_ineq {p : ℝ} (h0 : 0 ≤ p) (h1 : p < 1) (x y : ℝ) :
    (p * x + y) ^ 2 - x ^ 2 ≤ 2 * (y * x + y ^ 2 / (1 + p)) := by
  have hp : (0 : ℝ) < 1 + p := by linarith
  have hne : (1 + p : ℝ) ≠ 0 := hp.ne'
  have key : 2 * (y * x + y ^ 2 / (1 + p)) - ((p * x + y) ^ 2 - x ^ 2)
      = (1 - p) / (1 + p) * ((1 + p) * x + y) ^ 2 := by
    field_simp
    try ring
  have hn : 0 ≤ (1 - p) / (1 + p) * ((1 + p) * x + y) ^ 2 :=
    mul_nonneg (div_nonneg (by linarith) hp.le) (sq_nonneg _)
  linarith

private lemma point_ineq {p : ℝ} (h0 : 0 ≤ p) (h1 : p < 1) (h y : ℂ) :
    Complex.normSq ((p : ℂ) * h + y) - Complex.normSq h
      ≤ 2 * (y.re * h.re + y.im * h.im + Complex.normSq y / (1 + p)) := by
  have a := scalar_ineq h0 h1 h.re y.re
  have b := scalar_ineq h0 h1 h.im y.im
  have e1 : Complex.normSq y / (1 + p) = y.re ^ 2 / (1 + p) + y.im ^ 2 / (1 + p) := by
    rw [Complex.normSq_apply]
    ring
  have e2 : Complex.normSq ((p : ℂ) * h + y)
      = (p * h.re + y.re) ^ 2 + (p * h.im + y.im) ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have e3 : Complex.normSq h = h.re ^ 2 + h.im ^ 2 := by
    rw [Complex.normSq_apply]
    ring
  rw [e1, e2, e3]
  linarith

/-- The diagonal of `(1 - W P)⁻¹ W` has real parts at least `-1 / (1 + p_a)`. -/
theorem re_resolvent_diag_ge {W : Matrix m m ℂ} (hW : (1 - Wᴴ * W).PosSemidef) {p : m → ℝ}
    (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j < 1) (a : m) :
    -(1 / (1 + p a)) ≤ (((1 - W * diagonal (fun j => (p j : ℂ)))⁻¹ * W) a a).re := by
  obtain ⟨h, hh, ha⟩ := resolvent_vec (det_one_sub_mul_diagonal_ne_zero hW hp0 hp1) a
  rw [← ha]
  have h1 : ∑ i, Complex.normSq (h i)
      ≤ ∑ i, Complex.normSq ((p i : ℂ) * h i + (Pi.single a 1 : m → ℂ) i) := by
    have h2 := normSq_mulVec_le hW
      (fun j => (p j : ℂ) * h j + (Pi.single a 1 : m → ℂ) j)
    rw [hh] at h2
    exact h2
  have h3 : ∑ i, (Complex.normSq ((p i : ℂ) * h i + (Pi.single a 1 : m → ℂ) i)
        - Complex.normSq (h i))
      ≤ ∑ i, 2 * (((Pi.single a 1 : m → ℂ) i).re * (h i).re
          + ((Pi.single a 1 : m → ℂ) i).im * (h i).im
          + Complex.normSq ((Pi.single a 1 : m → ℂ) i) / (1 + p i)) :=
    Finset.sum_le_sum fun i _ => point_ineq (hp0 i) (hp1 i) (h i) _
  have h4 : ∑ i, 2 * (((Pi.single a 1 : m → ℂ) i).re * (h i).re
          + ((Pi.single a 1 : m → ℂ) i).im * (h i).im
          + Complex.normSq ((Pi.single a 1 : m → ℂ) i) / (1 + p i))
      = 2 * ((h a).re + 1 / (1 + p a)) := by
    rw [Finset.sum_eq_single a]
    · rw [Pi.single_eq_same]
      simp
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb]
      simp
    · intro hn
      exact absurd (Finset.mem_univ a) hn
  rw [Finset.sum_sub_distrib, h4] at h3
  linarith

private lemma trace_re_eq (R W : Matrix m m ℂ) (c : m → ℝ) :
    (R * (W * diagonal (fun j => (c j : ℂ)))).trace.re = ∑ j, c j * ((R * W) j j).re := by
  rw [← Matrix.mul_assoc]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma weight_eq (k t : ℝ) :
    k / (Real.exp t + 1) = k * Real.exp (-t) * (1 / (1 + Real.exp (-t))) := by
  rw [Real.exp_neg]
  have hE : 0 < Real.exp t := Real.exp_pos t
  generalize Real.exp t = E at hE
  have h1 : E ≠ 0 := hE.ne'
  have h2 : E + 1 ≠ 0 := by positivity
  have h3 : 1 + E⁻¹ = (E + 1) * E⁻¹ := by
    rw [add_mul, mul_inv_cancel₀ h1, one_mul]
  have h4 : E⁻¹ ≠ 0 := inv_ne_zero h1
  rw [h3, mul_one_div, mul_div_mul_right _ _ h4]

private lemma entry_deriv (W : Matrix m m ℂ) (κ : m → ℝ) (d : ℝ) (i k : m) :
    HasDerivAt
      (fun x : ℝ => (1 - W * diagonal (fun j => (Real.exp (-(κ j * x)) : ℂ))) i k)
      ((W * diagonal (fun j => ((κ j * Real.exp (-(κ j * d)) : ℝ) : ℂ))) i k) d := by
  have h0 : HasDerivAt (fun x : ℝ => -(κ k * x)) (-(κ k)) d := by
    have h := ((hasDerivAt_id' d).const_mul (κ k)).neg
    rw [mul_one] at h
    exact h
  have h1 : HasDerivAt (fun x : ℝ => Real.exp (-(κ k * x)))
      (-(κ k * Real.exp (-(κ k * d)))) d :=
    h0.exp.congr_deriv (by ring)
  have h2 : HasDerivAt (fun x : ℝ => ((Real.exp (-(κ k * x)) : ℝ) : ℂ))
      ((-(κ k * Real.exp (-(κ k * d))) : ℝ) : ℂ) d := h1.ofReal_comp
  have h3 := (h2.const_mul (W i k)).const_sub ((1 : Matrix m m ℂ) i k)
  have ef : (fun x : ℝ => (1 - W * diagonal (fun j => (Real.exp (-(κ j * x)) : ℂ))) i k)
      = fun x : ℝ => (1 : Matrix m m ℂ) i k - W i k * ((Real.exp (-(κ k * x)) : ℝ) : ℂ) :=
    funext fun x => by rw [Matrix.sub_apply, Matrix.mul_diagonal]
  have ed : (W * diagonal (fun j => ((κ j * Real.exp (-(κ j * d)) : ℝ) : ℂ))) i k
      = -(W i k * ((-(κ k * Real.exp (-(κ k * d))) : ℝ) : ℂ)) := by
    rw [Matrix.mul_diagonal, Complex.ofReal_neg, mul_neg, neg_neg]
  rw [ef, ed]
  exact h3

theorem hasDerivAt_repulsion {W : Matrix m m ℂ} (hW : (1 - Wᴴ * W).PosSemidef) {κ : m → ℝ}
    (hκ : ∀ j, 0 < κ j) {d : ℝ} (hd : 0 < d) :
    ∃ f, HasDerivAt (fun x => Real.log ‖(1 - W * diagonal (fun j => (Real.exp (-(κ j * x)) : ℂ))).det‖) f d ∧
      -∑ j, κ j / (Real.exp (κ j * d) + 1) ≤ f := by
  have hp0 : ∀ j, 0 ≤ Real.exp (-(κ j * d)) := fun j => (Real.exp_pos _).le
  have hp1 : ∀ j, Real.exp (-(κ j * d)) < 1 := by
    intro j
    have h : 0 < κ j * d := mul_pos (hκ j) hd
    have h' : -(κ j * d) < 0 := by linarith
    have h2 : Real.exp (-(κ j * d)) < Real.exp 0 := Real.exp_strictMono h'
    rw [Real.exp_zero] at h2
    exact h2
  have hdet : (1 - W * diagonal (fun j => (Real.exp (-(κ j * d)) : ℂ))).det ≠ 0 :=
    det_one_sub_mul_diagonal_ne_zero (p := fun j => Real.exp (-(κ j * d))) hW hp0 hp1
  have hb : -∑ j, κ j / (Real.exp (κ j * d) + 1)
      ≤ ((1 - W * diagonal (fun j => (Real.exp (-(κ j * d)) : ℂ)))⁻¹
          * (W * diagonal (fun j => ((κ j * Real.exp (-(κ j * d)) : ℝ) : ℂ)))).trace.re := by
    rw [trace_re_eq _ W (fun j => κ j * Real.exp (-(κ j * d))), ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hr : -(1 / (1 + Real.exp (-(κ j * d))))
        ≤ (((1 - W * diagonal (fun j => (Real.exp (-(κ j * d)) : ℂ)))⁻¹ * W) j j).re :=
      re_resolvent_diag_ge (p := fun j => Real.exp (-(κ j * d))) hW hp0 hp1 j
    have hc : 0 ≤ κ j * Real.exp (-(κ j * d)) := mul_nonneg (hκ j).le (hp0 j)
    have hm := mul_le_mul_of_nonneg_left hr hc
    rw [weight_eq, ← mul_neg]
    exact hm
  exact ⟨_, hasDerivAt_log_norm_det
    (M := fun x : ℝ => 1 - W * diagonal (fun j => (Real.exp (-(κ j * x)) : ℂ)))
    (M' := W * diagonal (fun j => ((κ j * Real.exp (-(κ j * d)) : ℝ) : ℂ)))
    (fun i k => entry_deriv W κ d i k) hdet, hb⟩

end CasimirCeiling
