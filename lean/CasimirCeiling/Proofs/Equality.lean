-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CasimirCeiling.Proofs.Pairs

/-!
# The case of equality

Proposition 3.3 at one frequency and one Bloch vector, for finitely many waves.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace CasimirCeiling

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped MatrixOrder in
/-- A semidefinite matrix is `E Eᴴ`. -/
private lemma eq_exists_factor {m : Type*} [Fintype m] [DecidableEq m] {M : Matrix m m ℂ}
    (hM : M.PosSemidef) : ∃ E : Matrix m m ℂ, E * Eᴴ = M := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  refine ⟨Bᴴ, ?_⟩
  rw [conjTranspose_conjTranspose, hB, star_eq_conjTranspose]

private lemma eq_mirror_aux {e y c : ℝ} (hy : e * y = 1) (h1 : e - 1 ≠ 0) (h2 : 1 - y ≠ 0) :
    -(y * -c) / (1 - y) = c / (e - 1) := by
  rw [div_eq_div_iff h2 h1]
  linear_combination c * hy

private lemma eq_hasDerivAt_mirror {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    HasDerivAt (fun x => Real.log (1 - Real.exp (-(c * x)))) (c / (Real.exp (c * d) - 1)) d := by
  have hcd : 0 < c * d := mul_pos hc hd
  have hlt : Real.exp (-(c * d)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgt : 1 < Real.exp (c * d) := Real.one_lt_exp_iff.mpr hcd
  have h0 : HasDerivAt (fun x : ℝ => -(c * x)) (-c) d := by
    have h := (hasDerivAt_id' d).const_mul (-c)
    have e : (fun x : ℝ => -(c * x)) = fun x => -c * x := by
      funext x
      ring
    have e' : -c * 1 = -c := by ring
    rw [e'] at h
    rw [e]
    exact h
  have hne : 1 - Real.exp (-(c * d)) ≠ 0 := (sub_pos.mpr hlt).ne'
  have h1 : HasDerivAt (fun x => Real.log (1 - Real.exp (-(c * x))))
      (-(Real.exp (-(c * d)) * -c) / (1 - Real.exp (-(c * d)))) d :=
    (h0.exp.const_sub 1).log hne
  have hy : Real.exp (c * d) * Real.exp (-(c * d)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 : -(Real.exp (-(c * d)) * -c) / (1 - Real.exp (-(c * d))) = c / (Real.exp (c * d) - 1) :=
    eq_mirror_aux hy (sub_pos.mpr hgt).ne' hne
  rw [h2] at h1
  exact h1

/-- The derivative for ideal mirrors. -/
private lemma eq_hasDerivAt_mirrors {m : Type*} [Fintype m] {κ : m → ℝ} (hκ : ∀ j, 0 < κ j) {d : ℝ}
    (hd : 0 < d) :
    HasDerivAt (fun x => ∑ j, Real.log (1 - Real.exp (-(2 * κ j * x))))
      (∑ j, 2 * κ j / (Real.exp (2 * κ j * d) - 1)) d := by
  have h : ∀ j ∈ (Finset.univ : Finset m),
      HasDerivAt (fun x => Real.log (1 - Real.exp (-(2 * κ j * x))))
        (2 * κ j / (Real.exp (2 * κ j * d) - 1)) d := fun j _ =>
    eq_hasDerivAt_mirror (mul_pos two_pos (hκ j)) hd
  exact HasDerivAt.fun_sum h

/-- A growing function with equal values at `-1` and `1` has derivative zero at `0`. -/
private lemma eq_deriv_zero {f f' : ℝ → ℝ} (hf : ∀ s, HasDerivAt f (f' s) s) (h0 : ∀ s, 0 ≤ f' s)
    (h : f 1 = f (-1)) : f' 0 = 0 := by
  have hm : Monotone f := by
    refine monotone_of_deriv_nonneg (fun x => (hf x).differentiableAt) (fun x => ?_)
    rw [(hf x).deriv]
    exact h0 x
  have he : Filter.EventuallyEq (nhds (0 : ℝ)) f (fun _ => f 1) := by
    filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)]
      with x hx
    exact le_antisymm (hm hx.2.le) (h.trans_le (hm hx.1.le))
  have hc : HasDerivAt (fun _ : ℝ => f 1) 0 (0 : ℝ) := by
    first
      | exact hasDerivAt_const _ _
      | exact hasDerivAt_const
  exact (hf 0).unique (hc.congr_of_eventuallyEq he)

private lemma eq_proj_zero {m c : Type*} [Fintype m] [DecidableEq m] [Fintype c] [DecidableEq c]
    {A : Matrix m c ℂ} (hA : A * Aᴴ = (4 : ℂ) • (1 : Matrix m m ℂ)) (Θ : c → ℝ) :
    proj A Θ 0 = (4 : ℂ)⁻¹ • (Aᴴ * A) := by
  have h1 : diagonal (fun a => (Real.exp (0 * Θ a) : ℂ)) = (1 : Matrix c c ℂ) := by simp
  have h2 : gram A Θ 0 = (4 : ℂ) • (1 : Matrix m m ℂ) := by
    have h3 : diagonal (fun a => (Real.exp (2 * 0 * Θ a) : ℂ)) = (1 : Matrix c c ℂ) := by simp
    rw [gram, h3, Matrix.mul_one, hA]
  have h4 : ((4 : ℂ) • (1 : Matrix m m ℂ))⁻¹ = (4 : ℂ)⁻¹ • (1 : Matrix m m ℂ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      mul_inv_cancel₀ (show (4 : ℂ) ≠ 0 by norm_num), one_smul]
  rw [proj, h1, h2, h4, Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul]

/-- If `k(1) = k(-1)`, then `(Aᴴ A)_ab = 0` where both fields differ. -/
private lemma eq_gram_entry {m c : Type*} [Fintype m] [DecidableEq m] [Fintype c] [DecidableEq c]
    {A : Matrix m c ℂ} (hA : A * Aᴴ = (4 : ℂ) • (1 : Matrix m m ℂ)) (Θ w : c → ℝ)
    (ho : ∀ a b, 0 ≤ (w a - w b) * (Θ a - Θ b))
    (hk : meanField A Θ w 1 = meanField A Θ w (-1)) (a b : c) (hw : w a ≠ w b) (hΘ : Θ a ≠ Θ b) :
    (Aᴴ * A) a b = 0 := by
  have h4 : (0 : ℂ) < 4 := by
    first
      | exact zero_lt_four
      | norm_num
      | (rw [Complex.lt_def]; norm_num)
  have hpos : (A * Aᴴ).PosDef := by
    rw [hA]
    exact Matrix.PosDef.smul Matrix.PosDef.one h4
  have n2 : ∀ s a b, 0 ≤ ‖proj A Θ s a b‖ ^ 2 * ((w a - w b) * (Θ a - Θ b)) := fun s a b =>
    mul_nonneg (sq_nonneg _) (ho a b)
  have n1 : ∀ s a, 0 ≤ ∑ b, ‖proj A Θ s a b‖ ^ 2 * ((w a - w b) * (Θ a - Θ b)) := fun s a =>
    Finset.sum_nonneg fun b _ => n2 s a b
  have h0 : ∑ a, ∑ b, ‖proj A Θ 0 a b‖ ^ 2 * ((w a - w b) * (Θ a - Θ b)) = 0 :=
    eq_deriv_zero (f := meanField A Θ w)
      (f' := fun s => ∑ a, ∑ b, ‖proj A Θ s a b‖ ^ 2 * ((w a - w b) * (Θ a - Θ b)))
      (fun s => hasDerivAt_meanField hpos Θ w s)
      (fun s => Finset.sum_nonneg fun a _ => n1 s a) hk
  have h1 : ∑ b, ‖proj A Θ 0 a b‖ ^ 2 * ((w a - w b) * (Θ a - Θ b)) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => n1 0 a)).mp h0 a (Finset.mem_univ a)
  have h2 : ‖proj A Θ 0 a b‖ ^ 2 * ((w a - w b) * (Θ a - Θ b)) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => n2 0 a b)).mp h1 b (Finset.mem_univ b)
  have h3 : (w a - w b) * (Θ a - Θ b) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hw) (sub_ne_zero.mpr hΘ)
  have h5 : ‖proj A Θ 0 a b‖ ^ 2 = 0 := (mul_eq_zero.mp h2).resolve_right h3
  have h6 : proj A Θ 0 a b = 0 := norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h5)
  rw [eq_proj_zero hA, Matrix.smul_apply, smul_eq_mul] at h6
  exact (mul_eq_zero.mp h6).resolve_left (inv_ne_zero (by norm_num))

private lemma eq_col_entry {m c k l : Type*} [Fintype m] (A : Matrix m c ℂ) (B : Matrix m k ℂ)
    (C : Matrix m l ℂ) (a b : c) (i : k) (j : l) (hB : ∀ x, A x a = B x i)
    (hC : ∀ x, A x b = C x j) : (Aᴴ * A) a b = (Bᴴ * C) i j := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [conjTranspose_apply, conjTranspose_apply, hB, hC]

private lemma eq_of_div {a b S d : ℝ} (hd : 0 < d) (h : S - S = -(a - b) / d) : a = b := by
  rw [sub_self] at h
  rcases div_eq_zero_iff.mp h.symm with h' | h' <;> linarith

/-- The heart of Proposition 3.3: equality for one contraction `W` on the doubled waves. -/
theorem attraction_equality {m : Type*} [Fintype m] [DecidableEq m] {W : Matrix m m ℂ}
    (hW : (1 - W * Wᴴ).PosSemidef) {κ : m → ℝ} (hκ : ∀ j, 0 < κ j) {d : ℝ} (hd : 0 < d)
    (h : HasDerivAt (fun x => Real.log ‖(1 - W * diagonal (fun j => (Real.exp (-(κ j * x)) : ℂ)) *
        (W * diagonal (fun j => (Real.exp (-(κ j * x)) : ℂ)))).det‖)
      (∑ j, 2 * κ j / (Real.exp (2 * κ j * d) - 1)) d) :
    W * Wᴴ = 1 ∧ W * W = 1 ∧ ∀ i j, κ i ≠ κ j → W i j = 0 := by
  obtain ⟨E, hE'⟩ := eq_exists_factor (hW.add hW)
  have hE : E * Eᴴ = (2 : ℂ) • (1 - W * Wᴴ) := by rw [hE', two_smul]
  have hs := eq_hasDerivAt_mirrors hκ hd
  have h1 := (h.fun_sub hs).unique (hasDerivAt_attraction hE hκ hd)
  have hk := eq_of_div hd h1
  have key : ∀ a b, field (fun j => speed (κ j * d)) a ≠ field (fun j => speed (κ j * d)) b →
      field (fun j => angle (κ j * d)) a ≠ field (fun j => angle (κ j * d)) b →
      ((columns W E)ᴴ * columns W E) a b = 0 := fun a b =>
    eq_gram_entry (columns_mul_conjTranspose hE) (field fun j => angle (κ j * d))
      (field fun j => speed (κ j * d)) (field_order hκ hd) hk a b
  have hsp : ∀ j, 0 < speed (κ j * d) := fun j => speed_pos (mul_pos (hκ j) hd)
  have han : ∀ j, 0 < angle (κ j * d) := fun j => angle_pos (mul_pos (hκ j) hd)
  -- the first copy and the second copy
  have hXY : (1 + W)ᴴ * (1 - W) = 0 := by
    ext i j
    refine (eq_col_entry (columns W E) (1 + W) (1 - W) (Sum.inl i) (Sum.inr (Sum.inl j)) i j
      (fun _ => rfl) (fun _ => rfl)).symm.trans (key _ _ ?_ ?_)
    · intro e
      have e' : -speed (κ i * d) = speed (κ j * d) := e
      have := hsp i
      have := hsp j
      linarith
    · intro e
      have e' : -angle (κ i * d) = angle (κ j * d) := e
      have := han i
      have := han j
      linarith
  -- the first copy and the third copy
  have hXE : (1 + W)ᴴ * E = 0 := by
    ext i j
    refine (eq_col_entry (columns W E) (1 + W) E (Sum.inl i) (Sum.inr (Sum.inr j)) i j
      (fun _ => rfl) (fun _ => rfl)).symm.trans (key _ _ ?_ ?_)
    · intro e
      have e' : -speed (κ i * d) = 0 := e
      have := hsp i
      linarith
    · intro e
      have e' : -angle (κ i * d) = 0 := e
      have := han i
      linarith
  -- the second copy and the third copy
  have hYE : (1 - W)ᴴ * E = 0 := by
    ext i j
    refine (eq_col_entry (columns W E) (1 - W) E (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)) i j
      (fun _ => rfl) (fun _ => rfl)).symm.trans (key _ _ ?_ ?_)
    · intro e
      have e' : speed (κ i * d) = 0 := e
      have := hsp i
      linarith
    · intro e
      have e' : angle (κ i * d) = 0 := e
      have := han i
      linarith
  have hE0 : E = 0 := by
    have h2 : (1 + W) + (1 - W) = (1 + 1 : Matrix m m ℂ) := by abel
    have h4 : (1 + W)ᴴ * E + (1 - W)ᴴ * E = 0 := by rw [hXE, hYE, add_zero]
    rw [← Matrix.add_mul, ← conjTranspose_add, h2, conjTranspose_add, conjTranspose_one,
      Matrix.add_mul, Matrix.one_mul] at h4
    ext i j
    have h5 : E i j + E i j = 0 := congrFun (congrFun h4 i) j
    have h6 : E i j = 0 := by linear_combination (1 / 2 : ℂ) * h5
    exact h6
  have hWW : W * Wᴴ = 1 := by
    rw [hE0, Matrix.zero_mul] at hE
    ext i j
    have h5 : (0 : ℂ) = 2 * ((1 : Matrix m m ℂ) i j - (W * Wᴴ) i j) := congrFun (congrFun hE i) j
    linear_combination (1 / 2 : ℂ) * h5
  have hWW' : Wᴴ * W = 1 := mul_eq_one_comm.mp hWW
  have hWs : Wᴴ = W := by
    rw [conjTranspose_add, conjTranspose_one, Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub,
      Matrix.mul_one, hWW'] at hXY
    have h5 : Wᴴ - W = 1 - W + (Wᴴ - 1) := by abel
    exact sub_eq_zero.mp (h5.trans hXY)
  have hSq : W * W = 1 := by
    have h5 := hWW
    rw [hWs] at h5
    exact h5
  refine ⟨hWW, hSq, fun i j hij => ?_⟩
  have hne : i ≠ j := fun e => hij (by rw [e])
  have hsa : speed (κ i * d) ≠ speed (κ j * d) ∧ angle (κ i * d) ≠ angle (κ j * d) := by
    rcases lt_or_gt_of_ne hij with hl | hl
    · have h5 := speed_angle_order (mul_pos (hκ i) hd) (mul_pos (hκ j) hd)
        (mul_lt_mul_of_pos_right hl hd)
      exact ⟨h5.1.ne', h5.2.ne'⟩
    · have h5 := speed_angle_order (mul_pos (hκ j) hd) (mul_pos (hκ i) hd)
        (mul_lt_mul_of_pos_right hl hd)
      exact ⟨h5.1.ne, h5.2.ne⟩
  have h0 : ((1 + W)ᴴ * (1 + W) : Matrix m m ℂ) i j = 0 := by
    refine (eq_col_entry (columns W E) (1 + W) (1 + W) (Sum.inl i) (Sum.inl j) i j
      (fun _ => rfl) (fun _ => rfl)).symm.trans (key _ _ ?_ ?_)
    · intro e
      have e' : -speed (κ i * d) = -speed (κ j * d) := e
      exact hsa.1 (neg_inj.mp e')
    · intro e
      have e' : -angle (κ i * d) = -angle (κ j * d) := e
      exact hsa.2 (neg_inj.mp e')
  have h5 : (1 + W)ᴴ * (1 + W) = 1 + W + (W + 1) := by
    rw [conjTranspose_add, conjTranspose_one, hWs, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add,
      Matrix.mul_one, hSq]
  rw [h5] at h0
  have h6 : (1 : Matrix m m ℂ) i j + W i j + (W i j + (1 : Matrix m m ℂ) i j) = 0 := h0
  rw [Matrix.one_apply_ne hne] at h6
  linear_combination (1 / 2 : ℂ) * h6

/-- For `R₁ R₂ = 1` and `R₁` between equal decay constants only, the function is that of ideal mirrors. -/
private lemma eq_finiteLogDet_mirrors {κ : n → ℝ} (hκ : ∀ j, 0 < κ j) {R₁ R₂ : Matrix n n ℂ}
    (b1 : R₁ * R₂ = 1) (hz : ∀ i j, κ i ≠ κ j → R₁ i j = 0) {x : ℝ} (hx : 0 < x) :
    finiteLogDet κ R₁ R₂ x = ∑ j, Real.log (1 - Real.exp (-(2 * κ j * x))) := by
  have hcx : diagonal (fun j => (Real.exp (-(κ j * x)) : ℂ)) * R₁ =
      R₁ * diagonal (fun j => (Real.exp (-(κ j * x)) : ℂ)) := by
    ext i j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hij : κ i = κ j
    · rw [hij, mul_comm]
    · rw [hz i j hij, zero_mul, mul_zero]
  have hee : ∀ j, (Real.exp (-(κ j * x)) : ℂ) * (Real.exp (-(κ j * x)) : ℂ) =
      (Real.exp (-(2 * κ j * x)) : ℂ) := by
    intro j
    have e : -(κ j * x) + -(κ j * x) = -(2 * κ j * x) := by ring
    rw [← Complex.ofReal_mul, ← Real.exp_add, e]
  have hm : diagonal (fun j => (Real.exp (-(κ j * x)) : ℂ)) * R₁ *
      (diagonal (fun j => (Real.exp (-(κ j * x)) : ℂ)) * R₂) =
      diagonal (fun j => (Real.exp (-(2 * κ j * x)) : ℂ)) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc R₁, ← hcx, Matrix.mul_assoc _ R₁ R₂, b1,
      Matrix.mul_one, Matrix.diagonal_mul_diagonal]
    exact congrArg diagonal (funext hee)
  have hsub : ∀ j, (1 : ℂ) - (Real.exp (-(2 * κ j * x)) : ℂ) =
      ((1 - Real.exp (-(2 * κ j * x)) : ℝ) : ℂ) := by
    intro j
    rw [Complex.ofReal_sub, Complex.ofReal_one]
  have h1m : (1 : Matrix n n ℂ) - diagonal (fun j => (Real.exp (-(2 * κ j * x)) : ℂ)) =
      diagonal (fun j => ((1 - Real.exp (-(2 * κ j * x)) : ℝ) : ℂ)) := by
    rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
    exact congrArg diagonal (funext hsub)
  have hpos : ∀ j, 0 < 1 - Real.exp (-(2 * κ j * x)) := by
    intro j
    have h2 : 0 < 2 * κ j * x := mul_pos (mul_pos two_pos (hκ j)) hx
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h2))
  have hne : ∀ j ∈ (Finset.univ : Finset n),
      ‖((1 - Real.exp (-(2 * κ j * x)) : ℝ) : ℂ)‖ ≠ 0 := fun j _ =>
    norm_ne_zero_iff.mpr (Complex.ofReal_ne_zero.mpr (hpos j).ne')
  rw [finiteLogDet, hm, h1m, Matrix.det_diagonal, norm_prod, Real.log_prod hne]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, Real.log_abs]

/-- Proposition 3.3: `f = f₀` if and only if `R₁` is unitary, `R₂ = R₁⁻¹` and `R₁` commutes with `P`. -/
theorem finite_equality {κ : n → ℝ} (hκ : ∀ j, 0 < κ j) {R₁ R₂ : Matrix n n ℂ}
    (h₁ : (1 - R₁ * R₁ᴴ).PosSemidef) (h₂ : (1 - R₂ * R₂ᴴ).PosSemidef) {d : ℝ} (hd : 0 < d) :
    HasDerivAt (finiteLogDet κ R₁ R₂) (∑ j, 2 * κ j / (Real.exp (2 * κ j * d) - 1)) d ↔
      R₁ ∈ unitaryGroup n ℂ ∧ R₂ = R₁⁻¹ ∧
        R₁ * diagonal (fun j => (Real.exp (-(κ j * d)) : ℂ)) =
          diagonal (fun j => (Real.exp (-(κ j * d)) : ℂ)) * R₁ := by
  constructor
  · intro h
    have hf : (fun x => Real.log ‖(1 - fromBlocks 0 R₁ R₂ 0 *
        diagonal (fun j : n ⊕ n => (Real.exp (-(Sum.elim κ κ j * x)) : ℂ)) * (fromBlocks 0 R₁ R₂ 0 *
        diagonal (fun j : n ⊕ n => (Real.exp (-(Sum.elim κ κ j * x)) : ℂ)))).det‖) =
        fun x => 2 * finiteLogDet κ R₁ R₂ x :=
      funext fun x => (two_mul_finiteLogDet κ R₁ R₂ x).symm
    have hs : (∑ j : n ⊕ n, 2 * Sum.elim κ κ j / (Real.exp (2 * Sum.elim κ κ j * d) - 1)) =
        2 * ∑ j, 2 * κ j / (Real.exp (2 * κ j * d) - 1) := by
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      exact (two_mul _).symm
    have h2 : HasDerivAt (fun x => Real.log ‖(1 - fromBlocks 0 R₁ R₂ 0 *
        diagonal (fun j : n ⊕ n => (Real.exp (-(Sum.elim κ κ j * x)) : ℂ)) * (fromBlocks 0 R₁ R₂ 0 *
        diagonal (fun j : n ⊕ n => (Real.exp (-(Sum.elim κ κ j * x)) : ℂ)))).det‖)
        (∑ j : n ⊕ n, 2 * Sum.elim κ κ j / (Real.exp (2 * Sum.elim κ κ j * d) - 1)) d := by
      rw [hf, hs]
      exact h.const_mul 2
    have hκ' : ∀ j : n ⊕ n, 0 < Sum.elim κ κ j := by
      rintro (j | j)
      · exact hκ j
      · exact hκ j
    obtain ⟨a, b, c⟩ := attraction_equality (W := fromBlocks 0 R₁ R₂ 0) (κ := Sum.elim κ κ)
      (double_contraction h₁ h₂) hκ' hd h2
    rw [fromBlocks_conjTranspose, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at a
    rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at b
    have a1 : R₁ * R₁ᴴ = 1 := by
      have h3 := a.1
      rw [Matrix.zero_mul, zero_add] at h3
      exact h3
    have b1 : R₁ * R₂ = 1 := by
      have h3 := b.1
      rw [Matrix.zero_mul, zero_add] at h3
      exact h3
    refine ⟨mem_unitaryGroup_iff.mpr a1, (Matrix.inv_eq_right_inv b1).symm, ?_⟩
    ext i j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hij : κ i = κ j
    · rw [hij, mul_comm]
    · have h3 : R₁ i j = 0 := c (Sum.inl i) (Sum.inr j) hij
      rw [h3, zero_mul, mul_zero]
  · rintro ⟨hu, hR, hc⟩
    have a1 : R₁ * R₁ᴴ = 1 := mem_unitaryGroup_iff.mp hu
    have b1 : R₁ * R₂ = 1 := by
      rw [hR, Matrix.inv_eq_right_inv a1]
      exact a1
    have hz : ∀ i j, κ i ≠ κ j → R₁ i j = 0 := by
      intro i j hij
      have h := congrFun (congrFun hc i) j
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at h
      have hne : (Real.exp (-(κ j * d)) : ℂ) - (Real.exp (-(κ i * d)) : ℂ) ≠ 0 := by
        intro e
        have e1 : Real.exp (-(κ j * d)) = Real.exp (-(κ i * d)) :=
          Complex.ofReal_injective (sub_eq_zero.mp e)
        have e2 : -(κ j * d) = -(κ i * d) := Real.exp_injective e1
        have e3 : κ j * d = κ i * d := neg_inj.mp e2
        exact hij (mul_right_cancel₀ hd.ne' e3).symm
      have h' : R₁ i j * ((Real.exp (-(κ j * d)) : ℂ) - (Real.exp (-(κ i * d)) : ℂ)) = 0 := by
        linear_combination h
      exact (mul_eq_zero.mp h').resolve_right hne
    refine (eq_hasDerivAt_mirrors hκ hd).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hd] with x hx
    exact eq_finiteLogDet_mirrors hκ b1 hz hx

end CasimirCeiling
