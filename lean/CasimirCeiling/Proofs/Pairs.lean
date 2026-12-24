-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CasimirCeiling.Proofs.Attraction
public import CasimirCeiling.Proofs.Repulsion

/-!
# Two bodies and finitely many waves

Theorems 3.2 and 3.4 and Proposition 3.5 at one frequency and one Bloch vector, for finitely many waves. The two
reflection matrices are put into one matrix `W = (0 R₁; R₂ 0)` on two copies of the waves.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace CasimirCeiling

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `ln |det (1 - P R₁ P R₂)|` with `P = diag e^{-κ d}`, for finitely many waves. -/
noncomputable def finiteLogDet (κ : n → ℝ) (R₁ R₂ : Matrix n n ℂ) (d : ℝ) : ℝ :=
  Real.log ‖(1 - diagonal (fun j => (Real.exp (-(κ j * d)) : ℂ)) * R₁ *
    (diagonal (fun j => (Real.exp (-(κ j * d)) : ℂ)) * R₂)).det‖

private theorem diag_double (κ : n → ℝ) (d : ℝ) :
    diagonal (fun j : n ⊕ n => (Real.exp (-(Sum.elim κ κ j * d)) : ℂ)) =
      fromBlocks (diagonal (fun j => (Real.exp (-(κ j * d)) : ℂ))) 0 0
        (diagonal (fun j => (Real.exp (-(κ j * d)) : ℂ))) := by
  rw [fromBlocks_diagonal]
  refine congrArg diagonal (funext fun j => ?_)
  rcases j with j | j <;> rfl

private theorem det_double (A B P : Matrix n n ℂ) :
    (1 - fromBlocks 0 A B 0 * fromBlocks P 0 0 P).det = (1 - P * A * (P * B)).det := by
  have h : (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) - fromBlocks 0 A B 0 * fromBlocks P 0 0 P =
      fromBlocks 1 (-(A * P)) (-(B * P)) 1 := by
    rw [← fromBlocks_one, fromBlocks_multiply, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
    simp
  rw [h, det_fromBlocks_one₂₂, neg_mul_neg, ← Matrix.mul_assoc (A * P) B P, det_one_sub_mul_comm]
  simp only [Matrix.mul_assoc]

private theorem det_double_sq (A B P : Matrix n n ℂ) :
    (1 - fromBlocks 0 A B 0 * fromBlocks P 0 0 P *
      (fromBlocks 0 A B 0 * fromBlocks P 0 0 P)).det = (1 - P * A * (P * B)).det ^ 2 := by
  have h : (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) - fromBlocks 0 A B 0 * fromBlocks P 0 0 P *
      (fromBlocks 0 A B 0 * fromBlocks P 0 0 P) =
      (1 - fromBlocks 0 A B 0 * fromBlocks P 0 0 P) *
        (1 - fromBlocks 0 (-A) (-B) 0 * fromBlocks P 0 0 P) := by
    have hneg : fromBlocks 0 (-A) (-B) 0 = -(fromBlocks 0 A B 0 : Matrix (n ⊕ n) (n ⊕ n) ℂ) := by
      rw [fromBlocks_neg, neg_zero]
    rw [hneg, Matrix.neg_mul, sub_neg_eq_add]
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
    abel
  rw [h, det_mul, det_double, det_double, Matrix.mul_neg, Matrix.mul_neg, neg_mul_neg, sq]

theorem finiteLogDet_eq_double (κ : n → ℝ) (R₁ R₂ : Matrix n n ℂ) (d : ℝ) :
    finiteLogDet κ R₁ R₂ d = Real.log ‖(1 - fromBlocks 0 R₁ R₂ 0 *
      diagonal (fun j : n ⊕ n => (Real.exp (-(Sum.elim κ κ j * d)) : ℂ))).det‖ := by
  unfold finiteLogDet
  rw [diag_double κ d, det_double]

theorem two_mul_finiteLogDet (κ : n → ℝ) (R₁ R₂ : Matrix n n ℂ) (d : ℝ) :
    2 * finiteLogDet κ R₁ R₂ d = Real.log ‖(1 - fromBlocks 0 R₁ R₂ 0 *
      diagonal (fun j : n ⊕ n => (Real.exp (-(Sum.elim κ κ j * d)) : ℂ)) * (fromBlocks 0 R₁ R₂ 0 *
      diagonal (fun j : n ⊕ n => (Real.exp (-(Sum.elim κ κ j * d)) : ℂ)))).det‖ := by
  unfold finiteLogDet
  rw [diag_double κ d, det_double_sq, norm_pow, Real.log_pow] <;> norm_num

open scoped MatrixOrder in
private theorem exists_sqrt {m : Type*} [Fintype m] [DecidableEq m] {M : Matrix m m ℂ}
    (hM : M.PosSemidef) : ∃ E : Matrix m m ℂ, M = E * Eᴴ := by
  obtain ⟨b, hb⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hM.nonneg
  refine ⟨b, ?_⟩
  rw [← star_eq_conjTranspose]
  exact hb

private theorem one_sub_double (A B : Matrix n n ℂ) :
    1 - fromBlocks 0 A B 0 * (fromBlocks 0 A B 0 : Matrix (n ⊕ n) (n ⊕ n) ℂ)ᴴ =
      fromBlocks (1 - A * Aᴴ) 0 0 (1 - B * Bᴴ) := by
  rw [fromBlocks_conjTranspose, fromBlocks_multiply, ← fromBlocks_one, sub_eq_add_neg,
    fromBlocks_neg, fromBlocks_add]
  simp [sub_eq_add_neg]

private theorem block_sq (C D : Matrix n n ℂ) :
    fromBlocks (C * Cᴴ) 0 0 (D * Dᴴ) =
      fromBlocks C 0 0 D * (fromBlocks C 0 0 D : Matrix (n ⊕ n) (n ⊕ n) ℂ)ᴴ := by
  rw [fromBlocks_conjTranspose, fromBlocks_multiply]
  simp

theorem double_contraction {R₁ R₂ : Matrix n n ℂ} (h₁ : (1 - R₁ * R₁ᴴ).PosSemidef)
    (h₂ : (1 - R₂ * R₂ᴴ).PosSemidef) :
    (1 - fromBlocks 0 R₁ R₂ 0 * (fromBlocks 0 R₁ R₂ 0 : Matrix (n ⊕ n) (n ⊕ n) ℂ)ᴴ).PosSemidef := by
  obtain ⟨C, hC⟩ := exists_sqrt h₁
  obtain ⟨D, hD⟩ := exists_sqrt h₂
  rw [one_sub_double, hC, hD, block_sq]
  exact posSemidef_self_mul_conjTranspose _

private theorem four_pos_complex : (0 : ℂ) < 4 := by
  first
    | norm_num
    | exact_mod_cast (by norm_num : (0 : ℝ) < 4)

private theorem meanField_mono {m c : Type*} [Fintype m] [DecidableEq m] [Fintype c] [DecidableEq c]
    {A : Matrix m c ℂ} (hA : (A * Aᴴ).PosDef) (Θ w : c → ℝ)
    (h : ∀ a b, 0 ≤ (w a - w b) * (Θ a - Θ b)) :
    meanField A Θ w (-1) ≤ meanField A Θ w 1 := by
  have hm : Monotone (meanField A Θ w) := by
    refine monotone_of_deriv_nonneg
      (fun s => (hasDerivAt_meanField hA Θ w s).differentiableAt) (fun s => ?_)
    rw [(hasDerivAt_meanField hA Θ w s).deriv]
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (sq_nonneg _) (h a b)
  exact hm (by norm_num)

private theorem hasDerivAt_log_one_sub_exp {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    HasDerivAt (fun x => Real.log (1 - Real.exp (-(c * x)))) (c / (Real.exp (c * d) - 1)) d := by
  have hcd : 0 < c * d := mul_pos hc hd
  have h1 : HasDerivAt (fun x : ℝ => -(c * x)) (-c) d := by
    have h0 : (fun x : ℝ => -(c * x)) = fun x => (-c) * x := funext fun x => by ring
    rw [h0]
    simpa only [mul_one] using (hasDerivAt_id' d).const_mul (-c)
  have h2 : HasDerivAt (fun x : ℝ => 1 - Real.exp (-(c * x)))
      (-(Real.exp (-(c * d)) * -c)) d := h1.exp.const_sub 1
  have hneg : -(c * d) < 0 := neg_lt_zero.mpr hcd
  have hlt : Real.exp (-(c * d)) < 1 := Real.exp_lt_one_iff.mpr hneg
  have hgt : 1 < Real.exp (c * d) := Real.one_lt_exp_iff.mpr hcd
  have hB : 1 - Real.exp (-(c * d)) ≠ 0 := (sub_pos.mpr hlt).ne'
  have hA : Real.exp (c * d) - 1 ≠ 0 := (sub_pos.mpr hgt).ne'
  have hie : Real.exp (-(c * d)) * Real.exp (c * d) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have e : c / (Real.exp (c * d) - 1) =
      -(Real.exp (-(c * d)) * -c) / (1 - Real.exp (-(c * d))) := by
    rw [div_eq_div_iff hA hB]
    linear_combination (-c) * hie
  rw [e]
  exact h2.log hB

private theorem hasDerivAt_ideal {m : Type*} [Fintype m] {κ : m → ℝ} (hκ : ∀ j, 0 < κ j) {d : ℝ}
    (hd : 0 < d) :
    HasDerivAt (fun x => ∑ j, Real.log (1 - Real.exp (-(2 * κ j * x))))
      (∑ j, 2 * κ j / (Real.exp (2 * κ j * d) - 1)) d :=
  HasDerivAt.fun_sum fun j _ => hasDerivAt_log_one_sub_exp (mul_pos two_pos (hκ j)) hd

private theorem hasDerivAt_half {F G S : ℝ → ℝ} {a b d : ℝ} (hF : HasDerivAt F a d)
    (hS : HasDerivAt S b d) (h : ∀ x, 2 * G x = F x + S x) : HasDerivAt G ((a + b) / 2) d := by
  have e : G = fun x => (F x + S x) / 2 := funext fun x => by
    rw [← h x]
    ring
  rw [e]
  exact (hF.add hS).div_const 2

/-- Theorems 3.2 and 3.4 for finitely many waves. -/
theorem finite_pressure {κ : n → ℝ} (hκ : ∀ j, 0 < κ j) {R₁ R₂ : Matrix n n ℂ}
    (h₁ : (1 - R₁ * R₁ᴴ).PosSemidef) (h₂ : (1 - R₂ * R₂ᴴ).PosSemidef) {d : ℝ} (hd : 0 < d) :
    ∃ f, HasDerivAt (finiteLogDet κ R₁ R₂) f d ∧ f ≤ ∑ j, 2 * κ j / (Real.exp (2 * κ j * d) - 1) ∧
      -∑ j, 2 * κ j / (Real.exp (κ j * d) + 1) ≤ f := by
  have hK : ∀ j : n ⊕ n, 0 < Sum.elim κ κ j := by
    rintro (j | j)
    · exact hκ j
    · exact hκ j
  have hW := double_contraction h₁ h₂
  obtain ⟨E, hE⟩ := exists_sqrt (M := (2 : ℂ) • (1 - fromBlocks 0 R₁ R₂ 0 *
    (fromBlocks 0 R₁ R₂ 0 : Matrix (n ⊕ n) (n ⊕ n) ℂ)ᴴ)) (by
      rw [two_smul]
      exact hW.add hW)
  have hA : (columns (fromBlocks 0 R₁ R₂ 0) E * (columns (fromBlocks 0 R₁ R₂ 0) E)ᴴ).PosDef := by
    rw [columns_mul_conjTranspose hE.symm]
    exact Matrix.PosDef.one.smul four_pos_complex
  have hm := meanField_mono hA (field fun j => angle (Sum.elim κ κ j * d))
    (field fun j => speed (Sum.elim κ κ j * d)) (field_order hK hd)
  have D := hasDerivAt_attraction hE.symm hK hd
  have S := hasDerivAt_ideal hK hd
  have key := hasDerivAt_half (G := finiteLogDet κ R₁ R₂) D S
    (fun x => (two_mul_finiteLogDet κ R₁ R₂ x).trans (sub_add_cancel _ _).symm)
  obtain ⟨g, hg, hb⟩ := hasDerivAt_repulsion (contraction_symm hW) hK hd
  have hg' : HasDerivAt (finiteLogDet κ R₁ R₂) g d :=
    hg.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => finiteLogDet_eq_double κ R₁ R₂ x)
  have hu := hg'.unique key
  refine ⟨g, hg', ?_, ?_⟩
  · have hs : ∑ j : n ⊕ n, 2 * Sum.elim κ κ j / (Real.exp (2 * Sum.elim κ κ j * d) - 1) =
        2 * ∑ j, 2 * κ j / (Real.exp (2 * κ j * d) - 1) := by
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      ring
    have hn := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr hm)) hd.le
    rw [hs] at hu
    linarith
  · have hs : ∑ j : n ⊕ n, Sum.elim κ κ j / (Real.exp (Sum.elim κ κ j * d) + 1) =
        ∑ j, 2 * κ j / (Real.exp (κ j * d) + 1) := by
      rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Sum.elim_inl, Sum.elim_inr]
      ring
    rw [← hs]
    exact hb

private theorem diag_comm {κ : n → ℝ} (d : ℝ) {A : Matrix n n ℂ}
    (hA : ∀ i j, κ i ≠ κ j → A i j = 0) :
    diagonal (fun j => (Real.exp (-(κ j * d)) : ℂ)) * A =
      A * diagonal (fun j => (Real.exp (-(κ j * d)) : ℂ)) := by
  ext i j
  rw [diagonal_mul, mul_diagonal]
  by_cases h : κ i = κ j
  · rw [h, mul_comm]
  · rw [hA i j h, mul_zero, zero_mul]

private theorem four_comm {P A B : Matrix n n ℂ} (c₁ : P * A = A * P) (c₂ : P * B = B * P) :
    P * A * (P * B) = A * B * (P * P) := by
  calc P * A * (P * B) = A * P * (B * P) := by rw [c₁, c₂]
    _ = A * (P * B) * P := by simp only [Matrix.mul_assoc]
    _ = A * (B * P) * P := by rw [c₂]
    _ = A * B * (P * P) := by simp only [Matrix.mul_assoc]

private theorem diag_sq (κ : n → ℝ) (d : ℝ) :
    diagonal (fun j => (Real.exp (-(κ j * d)) : ℂ)) * diagonal (fun j => (Real.exp (-(κ j * d)) : ℂ)) =
      diagonal (fun j => (Real.exp (-(2 * κ j * d)) : ℂ)) := by
  rw [diagonal_mul_diagonal]
  refine congrArg diagonal (funext fun j => ?_)
  show ((Real.exp (-(κ j * d)) : ℝ) : ℂ) * ((Real.exp (-(κ j * d)) : ℝ) : ℂ) =
    ((Real.exp (-(2 * κ j * d)) : ℝ) : ℂ)
  rw [← Complex.ofReal_mul, ← Real.exp_add,
    show -(κ j * d) + -(κ j * d) = -(2 * κ j * d) by ring]

/-- Proposition 3.5 for finitely many waves: `R₁` and `R₂` connect only waves with the same decay constant. -/
theorem finite_uniform {κ : n → ℝ} (hκ : ∀ j, 0 < κ j) {R₁ R₂ : Matrix n n ℂ}
    (h₁ : (1 - R₁ * R₁ᴴ).PosSemidef) (h₂ : (1 - R₂ * R₂ᴴ).PosSemidef)
    (hR₁ : ∀ i j, κ i ≠ κ j → R₁ i j = 0) (hR₂ : ∀ i j, κ i ≠ κ j → R₂ i j = 0) {d : ℝ} (hd : 0 < d) :
    ∃ f, HasDerivAt (finiteLogDet κ R₁ R₂) f d ∧ -∑ j, 2 * κ j / (Real.exp (2 * κ j * d) + 1) ≤ f := by
  have hfun : ∀ x, finiteLogDet κ R₁ R₂ x =
      Real.log ‖(1 - R₁ * R₂ * diagonal (fun j => (Real.exp (-(2 * κ j * x)) : ℂ))).det‖ := by
    intro x
    unfold finiteLogDet
    rw [four_comm (diag_comm x hR₁) (diag_comm x hR₂), diag_sq]
  obtain ⟨g, hg, hb⟩ := hasDerivAt_repulsion (contraction_symm (contraction_mul h₁ h₂))
    (κ := fun j => 2 * κ j) (fun j => mul_pos two_pos (hκ j)) hd
  exact ⟨g, hg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => hfun x), hb⟩

end CasimirCeiling
