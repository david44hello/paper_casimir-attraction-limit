-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Determinants and the Loewner order

Monotonicity of the determinant, the two determinant inequalities of Hua type behind the energy limits, and the
derivative of `ln |det|` along a path.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace CasimirCeiling

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Helpers over an abstract ring -/

private theorem ring_key {R : Type*} [Ring R] (a b c d P : R) (h1 : P + c * b * P = 1)
    (h2 : P + P * (c * b) = 1) :
    (1 + a * d) - (1 - a * b) * P * (1 - c * d) = (c + a) * (1 - b * P * c) * (b + d) := by
  have e1 : c * b * P = 1 - P := eq_sub_of_add_eq' h1
  have e2 : P * (c * b) = 1 - P := eq_sub_of_add_eq' h2
  have k1 : c * b * P * c * b = c * b - P * (c * b) := by
    rw [e1]; noncomm_ring
  have k2 : c * b * P * c * d = c * d - P * c * d := by
    rw [e1]; noncomm_ring
  have k3 : a * b * P * c * b = a * b - a * b * P := by
    have : a * b * P * c * b = a * b * (P * (c * b)) := by noncomm_ring
    rw [this, e2]; noncomm_ring
  have l1 : (1 + a * d) - (1 - a * b) * P * (1 - c * d)
      = 1 + a * d - P + P * c * d + a * b * P - a * b * P * c * d := by noncomm_ring
  have l2 : (c + a) * (1 - b * P * c) * (b + d)
      = c * b + c * d + a * b + a * d - c * b * P * c * b - c * b * P * c * d
        - a * b * P * c * b - a * b * P * c * d := by noncomm_ring
  rw [l1, l2, k1, k2, k3, e2]
  abel

private theorem ring_key' {R : Type*} [Ring R] (a b c d P : R) (h1 : P - c * b * P = 1)
    (h2 : P - P * (c * b) = 1) :
    (1 - a * b) * P * (1 - c * d) - (1 - a * d) = (c - a) * (1 + b * P * c) * (b - d) := by
  have h := ring_key a b (-c) (-d) P (by rw [← h1]; noncomm_ring) (by rw [← h2]; noncomm_ring)
  have l : (1 - a * b) * P * (1 - c * d) - (1 - a * d)
      = -((1 + a * -d) - (1 - a * b) * P * (1 - -c * -d)) := by noncomm_ring
  rw [l, h]
  noncomm_ring

private theorem ring_inv_add {R : Type*} [Ring R] (b c P : R) (h1 : P + c * b * P = 1) :
    (1 + b * c) * (1 - b * P * c) = 1 := by
  have l : (1 + b * c) * (1 - b * P * c) = 1 + b * c - b * (P + c * b * P) * c := by noncomm_ring
  rw [l, h1]
  noncomm_ring

private theorem ring_inv_sub {R : Type*} [Ring R] (b c P : R) (h1 : P * (1 - b * c) = 1) :
    (1 + c * P * b) * (1 - c * b) = 1 := by
  have l : (1 + c * P * b) * (1 - c * b) = 1 - c * b + c * (P * (1 - b * c)) * b := by
    noncomm_ring
  rw [l, h1]
  noncomm_ring

private theorem ring_conj {R : Type*} [Ring R] (L K X K' L' : R) :
    L * (1 + K * X * K') * L' = L * L' + L * K * X * (K' * L') := by
  noncomm_ring

private theorem ring_wave {R : Type*} [Ring R] (D S T : R) :
    D * D - D * S * (T * D) = D * (1 - S * T) * D := by
  noncomm_ring

private theorem grp_add {G : Type*} [AddCommGroup G] (a b c : G) :
    c + a - (c + b) = a - b := by abel

private theorem grp_sub {G : Type*} [AddCommGroup G] (a b c : G) :
    c - b - (c - a) = a - b := by abel

private theorem grp_tel {G : Type*} [AddCommGroup G] (a b c : G) :
    c - a + (a - b) = c - b := by abel

/-! ### Semidefinite matrices over `ℝ` or `ℂ` -/

section RC

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Unitary diagonalization. -/
private theorem psd_diag {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    ∃ (U : Matrix n n 𝕜) (lam : n → ℝ), Uᴴ * U = 1 ∧ (∀ i, 0 ≤ lam i) ∧
      A = U * diagonal (fun i => (lam i : 𝕜)) * Uᴴ := by
  refine ⟨(hA.1.eigenvectorUnitary : Matrix n n 𝕜), hA.1.eigenvalues, ?_,
    fun i => hA.eigenvalues_nonneg i, ?_⟩
  · exact Unitary.coe_star_mul_self hA.1.eigenvectorUnitary
  · have h := hA.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h

private theorem psd_root {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    ∃ L : Matrix n n 𝕜, A = L * Lᴴ := by
  obtain ⟨U, lam, -, h0, h⟩ := psd_diag hA
  refine ⟨U * diagonal (fun i => ((Real.sqrt (lam i) : ℝ) : 𝕜)), ?_⟩
  have hd : diagonal (fun i => ((Real.sqrt (lam i) : ℝ) : 𝕜)) *
      (diagonal (fun i => ((Real.sqrt (lam i) : ℝ) : 𝕜)))ᴴ = diagonal (fun i => (lam i : 𝕜)) := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 1
    funext i
    show ((Real.sqrt (lam i) : ℝ) : 𝕜) * star ((Real.sqrt (lam i) : ℝ) : 𝕜) = (lam i : 𝕜)
    rw [RCLike.star_def, RCLike.conj_ofReal, ← RCLike.ofReal_mul,
      Real.mul_self_sqrt (h0 i)]
  have e : ∀ D E : Matrix n n 𝕜, U * D * (E * Uᴴ) = U * (D * E) * Uᴴ := fun D E => by
    simp only [Matrix.mul_assoc]
  rw [conjTranspose_mul, e, hd]
  exact h

private theorem one_le_re_det {S : Matrix n n 𝕜} (hS : S.PosSemidef) :
    1 ≤ RCLike.re (1 + S).det := by
  obtain ⟨U, lam, hU, h0, h⟩ := psd_diag hS
  have h1 : (1 + S).det = ∏ i, (1 + (lam i : 𝕜)) := by
    calc (1 + S).det = (1 + U * (diagonal (fun i => (lam i : 𝕜)) * Uᴴ)).det := by
          rw [h, Matrix.mul_assoc]
      _ = (1 + diagonal (fun i => (lam i : 𝕜)) * Uᴴ * U).det := det_one_add_mul_comm _ _
      _ = (diagonal (fun i => 1 + (lam i : 𝕜))).det := by
          rw [Matrix.mul_assoc, hU, Matrix.mul_one, ← diagonal_one, diagonal_add]
      _ = _ := det_diagonal
  have h2 : ∏ i, (1 + (lam i : 𝕜)) = ((∏ i, (1 + lam i) : ℝ) : 𝕜) := by
    rw [RCLike.ofReal_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [RCLike.ofReal_add, RCLike.ofReal_one]
  rw [h1, h2, RCLike.ofReal_re]
  exact Finset.one_le_prod₀ fun i _ => by linarith [h0 i]

private theorem psd_re_det {A : Matrix n n 𝕜} (hA : A.PosSemidef) : 0 ≤ RCLike.re A.det :=
  (RCLike.nonneg_iff.mp hA.det_nonneg).1

private theorem pd_re_det {A : Matrix n n 𝕜} (hA : A.PosDef) :
    0 < RCLike.re A.det ∧ RCLike.im A.det = 0 := by
  have h : A.det = ((∏ i, hA.1.eigenvalues i : ℝ) : 𝕜) := by
    rw [hA.1.det_eq_prod_eigenvalues, RCLike.ofReal_prod]
  rw [h, RCLike.ofReal_re, RCLike.ofReal_im]
  exact ⟨Finset.prod_pos fun i _ => hA.eigenvalues_pos i, rfl⟩

private theorem psd_diagonal {f : n → ℝ} (h : ∀ i, 0 ≤ f i) :
    (diagonal (fun i => (f i : 𝕜))).PosSemidef :=
  posSemidef_diagonal_iff.mpr fun i => RCLike.ofReal_nonneg.mpr (h i)

private theorem pd_diagonal {f : n → ℝ} (h : ∀ i, 0 < f i) :
    (diagonal (fun i => (f i : 𝕜))).PosDef :=
  PosDef.diagonal fun i => RCLike.ofReal_pos.mpr (h i)

end RC

/-! ### The same for `ℂ`, with `Complex.re` -/

private theorem one_le_det_re {S : Matrix n n ℂ} (hS : S.PosSemidef) : 1 ≤ (1 + S).det.re :=
  one_le_re_det hS

private theorem psd_det_re {A : Matrix n n ℂ} (hA : A.PosSemidef) : 0 ≤ A.det.re :=
  psd_re_det hA

private theorem pd_det_re {A : Matrix n n ℂ} (hA : A.PosDef) : 0 < A.det.re :=
  (pd_re_det hA).1

private theorem pd_det_im {A : Matrix n n ℂ} (hA : A.PosDef) : A.det.im = 0 :=
  (pd_re_det hA).2

private theorem psd_diagonal_C {f : n → ℝ} (h : ∀ i, 0 ≤ f i) :
    (diagonal (fun i => (f i : ℂ))).PosSemidef :=
  psd_diagonal (𝕜 := ℂ) h

private theorem pd_diagonal_C {f : n → ℝ} (h : ∀ i, 0 < f i) :
    (diagonal (fun i => (f i : ℂ))).PosDef :=
  pd_diagonal (𝕜 := ℂ) h

private theorem pd_one : (1 : Matrix n n ℂ).PosDef := by
  have h := pd_diagonal_C (n := n) (f := fun _ => (1 : ℝ)) fun _ => one_pos
  have e : diagonal (fun _ : n => ((1 : ℝ) : ℂ)) = 1 := by
    rw [Complex.ofReal_one, diagonal_one]
  rwa [e] at h

private theorem re_conj_mul (z w : ℂ) : (z * w * star z).re = Complex.normSq z * w.re := by
  rw [Complex.star_def, Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- The determinant grows in the Loewner order. -/
theorem det_re_mono {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hAB : (B - A).PosSemidef) :
    A.det.re ≤ B.det.re := by
  have hBp : B.PosSemidef := by
    have h := hA.add hAB
    rwa [add_sub_cancel] at h
  by_cases h0 : A.det = 0
  · rw [h0, Complex.zero_re]
    exact psd_det_re hBp
  obtain ⟨L, hL⟩ := psd_root hA
  have hLd : L.det ≠ 0 := by
    intro h
    apply h0
    rw [hL, det_mul, h, zero_mul]
  have hu : IsUnit L.det := isUnit_iff_ne_zero.mpr hLd
  have hi : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv L hu
  have hi' : (L⁻¹)ᴴ * Lᴴ = 1 := by
    rw [← conjTranspose_mul, hi, conjTranspose_one]
  have hS : (L⁻¹ * (B - A) * (L⁻¹)ᴴ).PosSemidef := hAB.mul_mul_conjTranspose_same L⁻¹
  have hB : B = L * (1 + L⁻¹ * (B - A) * (L⁻¹)ᴴ) * Lᴴ := by
    have e : L * (1 + L⁻¹ * (B - A) * (L⁻¹)ᴴ) * Lᴴ
        = L * Lᴴ + L * L⁻¹ * (B - A) * ((L⁻¹)ᴴ * Lᴴ) := ring_conj _ _ _ _ _
    rw [e, hi, hi', ← hL, Matrix.one_mul, Matrix.mul_one, add_sub_cancel]
  have h1 := one_le_det_re hS
  have hAd : A.det.re = Complex.normSq L.det * (1 : ℂ).re := by
    rw [← re_conj_mul, mul_one, ← det_conjTranspose, ← det_mul, ← hL]
  have hBd : B.det.re = Complex.normSq L.det * (1 + L⁻¹ * (B - A) * (L⁻¹)ᴴ).det.re := by
    rw [← re_conj_mul, ← det_conjTranspose, ← det_mul, ← det_mul, ← hB]
  rw [hAd, hBd, Complex.one_re]
  exact mul_le_mul_of_nonneg_left h1 (Complex.normSq_nonneg _)

private theorem det_sandwich {X P N : Matrix n n ℂ} (hPN : P * N = 1) (hN : N.PosDef) :
    (X * P * Xᴴ).det.re * N.det.re = ‖X.det‖ ^ 2 := by
  have h1 : P.det * N.det = 1 := by rw [← det_mul, hPN, det_one]
  have h2 : (X * P * Xᴴ).det * N.det = X.det * 1 * star X.det := by
    rw [det_mul, det_mul, det_conjTranspose, ← h1]
    ring
  have h3 := congrArg Complex.re h2
  rw [re_conj_mul, Complex.mul_re, pd_det_im hN, Complex.one_re, mul_zero, sub_zero, mul_one] at h3
  rw [h3, Complex.sq_norm]

private theorem conjTranspose_one_sub_mul (A B : Matrix n n ℂ) :
    (1 - A * B)ᴴ = 1 - Bᴴ * Aᴴ := by
  rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul]

private theorem pd_one_add (B : Matrix n n ℂ) : (1 + Bᴴ * B).PosDef :=
  pd_one.add_posSemidef (posSemidef_conjTranspose_mul_self B)

private theorem psd_one_add (A : Matrix n n ℂ) : (1 + A * Aᴴ).PosSemidef :=
  PosSemidef.one.add (posSemidef_self_mul_conjTranspose A)

private theorem pd_inv {N : Matrix n n ℂ} (hN : N.PosDef) : N⁻¹ * N = 1 ∧ N * N⁻¹ = 1 := by
  have hd : N.det ≠ 0 := by
    intro h
    have h' := pd_det_re hN
    rw [h, Complex.zero_re] at h'
    exact lt_irrefl _ h'
  have hu : IsUnit N.det := isUnit_iff_ne_zero.mpr hd
  exact ⟨Matrix.nonsing_inv_mul N hu, Matrix.mul_nonsing_inv N hu⟩

/-- `|det (1 - A B)|² ≤ det (1 + A Aᴴ) det (1 + Bᴴ B)`. -/
theorem norm_det_one_sub_mul_sq_le (A B : Matrix n n ℂ) :
    ‖(1 - A * B).det‖ ^ 2 ≤ (1 + A * Aᴴ).det.re * (1 + Bᴴ * B).det.re := by
  have hN := pd_one_add B
  obtain ⟨hl, hr⟩ := pd_inv hN
  have h1 : (1 + Bᴴ * B)⁻¹ + Bᴴ * B * (1 + Bᴴ * B)⁻¹ = 1 := by
    have h := hr
    rwa [Matrix.add_mul, Matrix.one_mul] at h
  have h2 : (1 + Bᴴ * B)⁻¹ + (1 + Bᴴ * B)⁻¹ * (Bᴴ * B) = 1 := by
    have h := hl
    rwa [Matrix.mul_add, Matrix.mul_one] at h
  have hQ : (1 - B * (1 + Bᴴ * B)⁻¹ * Bᴴ).PosSemidef := by
    have e : (1 + B * Bᴴ)⁻¹ = 1 - B * (1 + Bᴴ * B)⁻¹ * Bᴴ :=
      Matrix.inv_eq_right_inv (ring_inv_add B Bᴴ _ h1)
    rw [← e]
    exact (psd_one_add B).inv
  have hP : ((1 - A * B) * (1 + Bᴴ * B)⁻¹ * (1 - A * B)ᴴ).PosSemidef :=
    hN.posSemidef.inv.mul_mul_conjTranspose_same _
  have hD : ((1 + A * Aᴴ) - (1 - A * B) * (1 + Bᴴ * B)⁻¹ * (1 - A * B)ᴴ).PosSemidef := by
    have h := hQ.mul_mul_conjTranspose_same (Bᴴ + A)
    rw [conjTranspose_add, conjTranspose_conjTranspose] at h
    have e : (1 + A * Aᴴ) - (1 - A * B) * (1 + Bᴴ * B)⁻¹ * (1 - Bᴴ * Aᴴ)
        = (Bᴴ + A) * (1 - B * (1 + Bᴴ * B)⁻¹ * Bᴴ) * (B + Aᴴ) := ring_key A B Bᴴ Aᴴ _ h1 h2
    rw [conjTranspose_one_sub_mul, e]
    exact h
  rw [← det_sandwich (X := 1 - A * B) hl hN]
  exact mul_le_mul_of_nonneg_right (det_re_mono hP hD) (pd_det_re hN).le

/-- `det (1 - A Aᴴ) det (1 - Bᴴ B) ≤ |det (1 - A B)|²` for strict contractions. -/
theorem le_norm_det_one_sub_mul_sq {A B : Matrix n n ℂ} (hA : (1 - A * Aᴴ).PosDef)
    (hB : (1 - Bᴴ * B).PosDef) :
    (1 - A * Aᴴ).det.re * (1 - Bᴴ * B).det.re ≤ ‖(1 - A * B).det‖ ^ 2 := by
  obtain ⟨hl, hr⟩ := pd_inv hB
  have h1 : (1 - Bᴴ * B)⁻¹ - Bᴴ * B * (1 - Bᴴ * B)⁻¹ = 1 := by
    have h := hr
    rwa [Matrix.sub_mul, Matrix.one_mul] at h
  have h2 : (1 - Bᴴ * B)⁻¹ - (1 - Bᴴ * B)⁻¹ * (Bᴴ * B) = 1 := by
    have h := hl
    rwa [Matrix.mul_sub, Matrix.mul_one] at h
  have hQ : (1 + B * (1 - Bᴴ * B)⁻¹ * Bᴴ).PosSemidef :=
    PosSemidef.one.add (hB.posSemidef.inv.mul_mul_conjTranspose_same B)
  have hD : ((1 - A * B) * (1 - Bᴴ * B)⁻¹ * (1 - A * B)ᴴ - (1 - A * Aᴴ)).PosSemidef := by
    have h := hQ.mul_mul_conjTranspose_same (Bᴴ - A)
    rw [conjTranspose_sub, conjTranspose_conjTranspose] at h
    have e : (1 - A * B) * (1 - Bᴴ * B)⁻¹ * (1 - Bᴴ * Aᴴ) - (1 - A * Aᴴ)
        = (Bᴴ - A) * (1 + B * (1 - Bᴴ * B)⁻¹ * Bᴴ) * (B - Aᴴ) := ring_key' A B Bᴴ Aᴴ _ h1 h2
    rw [conjTranspose_one_sub_mul, e]
    exact h
  rw [← det_sandwich (X := 1 - A * B) hl hB]
  exact mul_le_mul_of_nonneg_right (det_re_mono hA.posSemidef hD) (pd_det_re hB).le

/-! ### Finitely many waves -/

private theorem one_add_diag (p : n → ℝ) :
    1 + diagonal (fun j => (p j : ℂ)) * diagonal (fun j => (p j : ℂ))
      = diagonal (fun j => ((1 + p j ^ 2 : ℝ) : ℂ)) := by
  rw [diagonal_mul_diagonal, ← diagonal_one, diagonal_add]
  congr 1
  funext j
  push_cast
  ring

private theorem one_sub_diag (p : n → ℝ) :
    1 - diagonal (fun j => (p j : ℂ)) * diagonal (fun j => (p j : ℂ))
      = diagonal (fun j => ((1 - p j ^ 2 : ℝ) : ℂ)) := by
  rw [diagonal_mul_diagonal, ← diagonal_one, diagonal_sub]
  congr 1
  funext j
  push_cast
  ring

private theorem det_diag_re (f : n → ℝ) :
    (diagonal (fun j => (f j : ℂ))).det.re = ∏ j, f j := by
  rw [det_diagonal, ← Complex.ofReal_prod, Complex.ofReal_re]

private theorem diag_star (p : n → ℝ) :
    (diagonal (fun j => (p j : ℂ)))ᴴ = diagonal (fun j => (p j : ℂ)) := by
  rw [diagonal_conjTranspose]
  congr 1
  funext j
  show star ((p j : ℝ) : ℂ) = (p j : ℂ)
  rw [Complex.star_def, Complex.conj_ofReal]

private theorem wave_diff (p : n → ℝ) {R : Matrix n n ℂ} (h : (1 - R * Rᴴ).PosSemidef) :
    (diagonal (fun j => (p j : ℂ)) * diagonal (fun j => (p j : ℂ)) -
      diagonal (fun j => (p j : ℂ)) * R * (diagonal (fun j => (p j : ℂ)) * R)ᴴ).PosSemidef := by
  have h' := h.mul_mul_conjTranspose_same (diagonal (fun j => (p j : ℂ)))
  rw [diag_star p] at h'
  rw [conjTranspose_mul, diag_star p]
  have e : ∀ D : Matrix n n ℂ, D * D - D * R * (Rᴴ * D) = D * (1 - R * Rᴴ) * D :=
    fun D => ring_wave D R Rᴴ
  rw [e]
  exact h'

private theorem wave_up (p : n → ℝ) {R : Matrix n n ℂ} (h : (1 - R * Rᴴ).PosSemidef) :
    (1 + diagonal (fun j => (p j : ℂ)) * R * (diagonal (fun j => (p j : ℂ)) * R)ᴴ).det.re
      ≤ ∏ j, (1 + p j ^ 2) := by
  have e : (1 + diagonal (fun j => (p j : ℂ)) * diagonal (fun j => (p j : ℂ))).det.re
      = ∏ j, (1 + p j ^ 2) := by
    rw [one_add_diag p, det_diag_re]
  rw [← e]
  refine det_re_mono (psd_one_add _) ?_
  rw [grp_add]
  exact wave_diff p h

private theorem sq_lt_one_of {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : 0 < 1 - x ^ 2 := by
  nlinarith

private theorem wave_low {p : n → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j < 1)
    {R : Matrix n n ℂ} (h : (1 - R * Rᴴ).PosSemidef) :
    ∏ j, (1 - p j ^ 2) ≤
      (1 - diagonal (fun j => (p j : ℂ)) * R * (diagonal (fun j => (p j : ℂ)) * R)ᴴ).det.re := by
  have e : (1 - diagonal (fun j => (p j : ℂ)) * diagonal (fun j => (p j : ℂ))).det.re
      = ∏ j, (1 - p j ^ 2) := by
    rw [one_sub_diag p, det_diag_re]
  rw [← e]
  refine det_re_mono ?_ ?_
  · rw [one_sub_diag p]
    exact psd_diagonal_C fun j => (sq_lt_one_of (hp0 j) (hp1 j)).le
  · rw [grp_sub]
    exact wave_diff p h

private theorem wave_pd {p : n → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j < 1)
    {R : Matrix n n ℂ} (h : (1 - R * Rᴴ).PosSemidef) :
    (1 - diagonal (fun j => (p j : ℂ)) * R * (diagonal (fun j => (p j : ℂ)) * R)ᴴ).PosDef := by
  have hd : (1 - diagonal (fun j => (p j : ℂ)) * diagonal (fun j => (p j : ℂ))).PosDef := by
    rw [one_sub_diag p]
    exact pd_diagonal_C fun j => sq_lt_one_of (hp0 j) (hp1 j)
  have hs := hd.add_posSemidef (wave_diff p h)
  rwa [grp_tel] at hs

private theorem pd_swap {B : Matrix n n ℂ} (h : (1 - B * Bᴴ).PosDef) : (1 - Bᴴ * B).PosDef := by
  have hT : (1 + Bᴴ * (1 - B * Bᴴ)⁻¹ * B).PosDef := by
    have h' := h.posSemidef.inv.mul_mul_conjTranspose_same Bᴴ
    rw [conjTranspose_conjTranspose] at h'
    exact pd_one.add_posSemidef h'
  have e : (1 + Bᴴ * (1 - B * Bᴴ)⁻¹ * B)⁻¹ = 1 - Bᴴ * B :=
    Matrix.inv_eq_right_inv (ring_inv_sub B Bᴴ _ (pd_inv h).1)
  rw [← e]
  exact hT.inv

private theorem wave_sq_le {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_contra hc
  have hc' : y < x := not_le.mp hc
  nlinarith

private theorem finite_core {A B : Matrix n n ℂ} {lo up : ℝ} (hlo : 0 ≤ lo) (hup : 0 ≤ up)
    (u1 : (1 + A * Aᴴ).det.re ≤ up) (u2 : (1 + B * Bᴴ).det.re ≤ up)
    (l1 : lo ≤ (1 - A * Aᴴ).det.re) (l2 : lo ≤ (1 - B * Bᴴ).det.re)
    (d1 : (1 - A * Aᴴ).PosDef) (d2 : (1 - B * Bᴴ).PosDef) :
    lo ≤ ‖(1 - A * B).det‖ ∧ ‖(1 - A * B).det‖ ≤ up := by
  constructor
  · refine wave_sq_le (norm_nonneg _) ?_
    refine le_trans ?_ (le_norm_det_one_sub_mul_sq d1 (pd_swap d2))
    rw [← det_one_sub_mul_comm B Bᴴ, sq]
    exact mul_le_mul l1 l2 hlo (hlo.trans l1)
  · refine wave_sq_le hup ?_
    refine (norm_det_one_sub_mul_sq_le A B).trans ?_
    rw [← det_one_add_mul_comm B Bᴴ, sq]
    exact mul_le_mul u1 u2 (psd_det_re (psd_one_add B)) hup

/-- Theorem 3.1 for finitely many waves. -/
theorem finite_energy {p : n → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j < 1) {R₁ R₂ : Matrix n n ℂ}
    (h₁ : (1 - R₁ * R₁ᴴ).PosSemidef) (h₂ : (1 - R₂ * R₂ᴴ).PosSemidef) :
    ∏ j, (1 - p j ^ 2) ≤
        ‖(1 - diagonal (fun j => (p j : ℂ)) * R₁ * (diagonal (fun j => (p j : ℂ)) * R₂)).det‖ ∧
      ‖(1 - diagonal (fun j => (p j : ℂ)) * R₁ * (diagonal (fun j => (p j : ℂ)) * R₂)).det‖ ≤
        ∏ j, (1 + p j ^ 2) :=
  finite_core
    (Finset.prod_nonneg fun j _ => (sq_lt_one_of (hp0 j) (hp1 j)).le)
    (Finset.prod_nonneg fun j _ => by positivity)
    (wave_up p h₁) (wave_up p h₂) (wave_low hp0 hp1 h₁) (wave_low hp0 hp1 h₂)
    (wave_pd hp0 hp1 h₁) (wave_pd hp0 hp1 h₂)

/-! ### The derivative of `ln |det|` -/

private theorem prod_updateCol (A : Matrix n n ℂ) (c : n → ℂ) (i : n) (σ : Equiv.Perm n) :
    ∏ j, A.updateCol i c (σ j) j = (∏ j ∈ Finset.univ.erase i, A (σ j) j) * c (σ i) := by
  rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i), updateCol_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [updateCol_ne (Finset.ne_of_mem_erase hj)]

private theorem trace_adjugate_mul (A A' : Matrix n n ℂ) :
    ∑ i, (A.updateCol i (fun k => A' k i)).det = (A.adjugate * A').trace := by
  unfold Matrix.trace
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← cramer_apply, cramer_eq_adjugate_mulVec]
  first
    | rfl
    | simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

private theorem hasDerivAt_det {M : ℝ → Matrix n n ℂ} {M' : Matrix n n ℂ} {d : ℝ}
    (hM : ∀ i j, HasDerivAt (fun x => M x i j) (M' i j) d) :
    HasDerivAt (fun x => (M x).det) ((M d).adjugate * M').trace d := by
  have h1 : ∀ σ : Equiv.Perm n, HasDerivAt (fun x => ∏ i, M x (σ i) i)
      (∑ i, (∏ j ∈ Finset.univ.erase i, M d (σ j) j) • M' (σ i) i) d := fun σ =>
    HasDerivAt.fun_finsetProd fun i _ => hM (σ i) i
  have h2 : HasDerivAt
      (fun x => ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, M x (σ i) i)
      (∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∑ i, (∏ j ∈ Finset.univ.erase i, M d (σ j) j) • M' (σ i) i) d :=
    HasDerivAt.fun_sum fun σ _ => (h1 σ).const_mul _
  have e1 : (fun x => (M x).det) =
      fun x => ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, M x (σ i) i :=
    funext fun x => det_apply' (M x)
  have e2 : ((M d).adjugate * M').trace = ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∑ i, (∏ j ∈ Finset.univ.erase i, M d (σ j) j) • M' (σ i) i := by
    rw [← trace_adjugate_mul]
    simp only [det_apply', prod_updateCol, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_comm
  rw [e1, e2]
  exact h2

private theorem real_quot {a b s t : ℝ} (h : a * a + b * b ≠ 0) :
    1 / 2 * (((a * s - b * t) * a + a * (a * s - b * t)
      + ((a * t + b * s) * b + b * (a * t + b * s))) / (a * a + b * b)) = s := by
  have e : (a * s - b * t) * a + a * (a * s - b * t)
      + ((a * t + b * s) * b + b * (a * t + b * s)) = 2 * s * (a * a + b * b) := by ring
  rw [e, mul_div_assoc, div_self h]
  ring

private theorem log_norm_eq (z : ℂ) :
    Real.log ‖z‖ = 1 / 2 * Real.log (z.re * z.re + z.im * z.im) := by
  rw [← Complex.normSq_apply, ← Complex.sq_norm, Real.log_pow]
  push_cast
  ring

private theorem hasDerivAt_log_norm {z : ℝ → ℂ} {t : ℂ} {d : ℝ}
    (hz : HasDerivAt z (z d * t) d) (h0 : z d ≠ 0) :
    HasDerivAt (fun x => Real.log ‖z x‖) t.re d := by
  have hre : HasDerivAt (fun x => (z x).re) (z d * t).re d :=
    (Complex.reCLM.hasFDerivAt (x := z d)).comp_hasDerivAt d hz
  have him : HasDerivAt (fun x => (z x).im) (z d * t).im d :=
    (Complex.imCLM.hasFDerivAt (x := z d)).comp_hasDerivAt d hz
  have hN : HasDerivAt (fun x => (z x).re * (z x).re + (z x).im * (z x).im)
      ((z d * t).re * (z d).re + (z d).re * (z d * t).re
        + ((z d * t).im * (z d).im + (z d).im * (z d * t).im)) d :=
    (hre.mul hre).add (him.mul him)
  have hne : (z d).re * (z d).re + (z d).im * (z d).im ≠ 0 := by
    rw [← Complex.normSq_apply]
    exact fun h => h0 (Complex.normSq_eq_zero.mp h)
  have hL : HasDerivAt
      (fun x => 1 / 2 * Real.log ((z x).re * (z x).re + (z x).im * (z x).im))
      (1 / 2 * (((z d * t).re * (z d).re + (z d).re * (z d * t).re
        + ((z d * t).im * (z d).im + (z d).im * (z d * t).im))
          / ((z d).re * (z d).re + (z d).im * (z d).im))) d :=
    (hN.log hne).const_mul (1 / 2 : ℝ)
  rw [Complex.mul_re, Complex.mul_im, real_quot hne] at hL
  have e : (fun x => Real.log ‖z x‖) =
      fun x => 1 / 2 * Real.log ((z x).re * (z x).re + (z x).im * (z x).im) :=
    funext fun x => log_norm_eq (z x)
  rw [e]
  exact hL

/-- `(ln |det M|)' = Re Tr (M⁻¹ M')`. -/
theorem hasDerivAt_log_norm_det {M : ℝ → Matrix n n ℂ} {M' : Matrix n n ℂ} {d : ℝ}
    (hM : ∀ i j, HasDerivAt (fun x => M x i j) (M' i j) d) (hdet : (M d).det ≠ 0) :
    HasDerivAt (fun x => Real.log ‖(M x).det‖) ((M d)⁻¹ * M').trace.re d := by
  have e : (M d).det * ((M d)⁻¹ * M').trace = ((M d).adjugate * M').trace := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      mul_inv_cancel_left₀ hdet]
  have h := hasDerivAt_det hM
  rw [← e] at h
  exact hasDerivAt_log_norm (z := fun x => (M x).det) h hdet

end CasimirCeiling
