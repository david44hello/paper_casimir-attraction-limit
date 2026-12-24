-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CasimirCeiling.Proofs.Gram

/-!
# The attractive pressure for finitely many waves

The core of Theorem 3.2. For a contraction `W` and `P = diag e^{-κ d}` the function
`ln |det (1 - (W P)²)| - ∑ ln (1 - e^{-2κ d})` falls when `d` grows.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace CasimirCeiling

section Core
variable {m : Type*} [Fintype m] [DecidableEq m]

/-- `θ` with `tanh (κ d / 2) = e^{-2θ}`. -/
noncomputable def angle (x : ℝ) : ℝ := -(Real.log (Real.tanh (x / 2))) / 2

/-- `v = x / (2 sinh x)`. -/
noncomputable def speed (x : ℝ) : ℝ := x / (2 * Real.sinh x)

/-- The fields on the columns of `(X | Y | E)`. -/
noncomputable def field (u : m → ℝ) : m ⊕ m ⊕ m → ℝ :=
  Sum.elim (fun a => -u a) (Sum.elim u fun _ => 0)

/-- The columns `(1 + W | 1 - W | E)` with `E Eᴴ = 2 (1 - W Wᴴ)`. -/
def columns (W E : Matrix m m ℂ) : Matrix m (m ⊕ m ⊕ m) ℂ := fromCols (1 + W) (fromCols (1 - W) E)

theorem columns_mul_conjTranspose {W E : Matrix m m ℂ} (hE : E * Eᴴ = (2 : ℂ) • (1 - W * Wᴴ)) :
    columns W E * (columns W E)ᴴ = (4 : ℂ) • 1 := by
  have h4 : (4 : ℂ) • (1 : Matrix m m ℂ) = 1 + 1 + (1 + 1) := by
    rw [show (4 : ℂ) = 1 + 1 + (1 + 1) by norm_num, add_smul, add_smul, one_smul]
  rw [columns, conjTranspose_fromCols_eq_fromRows_conjTranspose,
    conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows, fromCols_mul_fromRows,
    hE, h4, conjTranspose_add, conjTranspose_sub, conjTranspose_one, two_smul]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_one]
  abel

private theorem tanh_half_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh (x / 2) := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.2 (by linarith)) (Real.cosh_pos _)

private theorem angle_alg {κ d S C : ℝ} (hd : d ≠ 0) (hS : S ≠ 0) (hC : C ≠ 0)
    (hcs : C ^ 2 - S ^ 2 = 1) :
    -1 / 2 * ((C * (κ / 2) * C - S * (S * (κ / 2))) / C ^ 2 / (S / C)) =
      -(κ * d / (2 * (2 * S * C)) / d) := by
  have hnum : C * (κ / 2) * C - S * (S * (κ / 2)) = κ / 2 := by
    linear_combination (κ / 2) * hcs
  rw [hnum]
  first
    | (field_simp; done)
    | (field_simp; ring)
    | (field_simp; norm_num; done)

theorem hasDerivAt_angle {κ d : ℝ} (hκ : 0 < κ) (hd : 0 < d) :
    HasDerivAt (fun x => angle (κ * x)) (-(speed (κ * d) / d)) d := by
  have hx : 0 < κ * d := mul_pos hκ hd
  have hS : 0 < Real.sinh (κ * d / 2) := Real.sinh_pos_iff.2 (by linarith)
  have hC : 0 < Real.cosh (κ * d / 2) := Real.cosh_pos _
  have hcs : Real.cosh (κ * d / 2) ^ 2 - Real.sinh (κ * d / 2) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq _
  have hs : Real.sinh (κ * d) = 2 * Real.sinh (κ * d / 2) * Real.cosh (κ * d / 2) := by
    rw [← Real.sinh_two_mul]
    congr 1
    ring
  have h1 : HasDerivAt (fun x : ℝ => κ * x / 2) (κ / 2) d :=
    (((hasDerivAt_id' d).const_mul κ).div_const 2).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x : ℝ => Real.sinh (κ * x / 2) / Real.cosh (κ * x / 2))
      ((Real.cosh (κ * d / 2) * (κ / 2) * Real.cosh (κ * d / 2) -
        Real.sinh (κ * d / 2) * (Real.sinh (κ * d / 2) * (κ / 2))) / Real.cosh (κ * d / 2) ^ 2) d :=
    h1.sinh.fun_div h1.cosh hC.ne'
  have h3 := (h2.log (div_pos hS hC).ne').const_mul (-1 / 2 : ℝ)
  have e : (fun x => angle (κ * x)) =
      fun x : ℝ => -1 / 2 * Real.log (Real.sinh (κ * x / 2) / Real.cosh (κ * x / 2)) := by
    funext x
    rw [angle, Real.tanh_eq_sinh_div_cosh]
    ring
  rw [e]
  refine h3.congr_deriv ?_
  rw [speed, hs]
  exact angle_alg hd.ne' hS.ne' hC.ne' hcs

/-- `v` and `θ` are ordered in the same way. -/
theorem speed_angle_order {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x < y) :
    speed y < speed x ∧ angle y < angle x := by
  have hsx : 0 < Real.sinh x := Real.sinh_pos_iff.2 hx
  have hsy : 0 < Real.sinh y := Real.sinh_pos_iff.2 hy
  constructor
  · have hconv : StrictConvexOn ℝ (Set.Ici 0) Real.sinh := by
      refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ici 0)
        Real.continuous_sinh.continuousOn ?_
      rw [Real.deriv_sinh]
      exact Real.cosh_strictMonoOn.mono interior_subset
    have h := hconv.secant_strict_mono (a := 0) (x := x) (y := y) (Set.mem_Ici.2 le_rfl)
      (Set.mem_Ici.2 hx.le) (Set.mem_Ici.2 hy.le) hx.ne' hy.ne' hxy
    simp only [Real.sinh_zero, sub_zero] at h
    rw [div_lt_div_iff₀ hx hy] at h
    unfold speed
    rw [div_lt_div_iff₀ (mul_pos two_pos hsy) (mul_pos two_pos hsx)]
    nlinarith [h]
  · have hlt : Real.tanh (x / 2) < Real.tanh (y / 2) := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
        div_lt_div_iff₀ (Real.cosh_pos _) (Real.cosh_pos _)]
      have h : 0 < Real.sinh (y / 2 - x / 2) := Real.sinh_pos_iff.2 (by linarith)
      rw [Real.sinh_sub] at h
      nlinarith [h]
    have h := Real.log_lt_log (tanh_half_pos hx) hlt
    unfold angle
    linarith

theorem angle_pos {x : ℝ} (hx : 0 < x) : 0 < angle x := by
  have h := Real.log_neg (tanh_half_pos hx) (Real.tanh_lt_one (x / 2))
  unfold angle
  linarith

theorem speed_pos {x : ℝ} (hx : 0 < x) : 0 < speed x := by
  unfold speed
  exact div_pos hx (mul_pos two_pos (Real.sinh_pos_iff.2 hx))

private theorem pair_order {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 ≤ (speed x - speed y) * (angle x - angle y) := by
  rcases lt_trichotomy x y with h | h | h
  · obtain ⟨h1, h2⟩ := speed_angle_order hx hy h
    exact mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 h2.le)
  · rw [h]
    simp
  · obtain ⟨h1, h2⟩ := speed_angle_order hy hx h
    nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h2)]

theorem field_order {κ : m → ℝ} (hκ : ∀ j, 0 < κ j) {d : ℝ} (hd : 0 < d) (a b : m ⊕ m ⊕ m) :
    0 ≤ (field (fun j => speed (κ j * d)) a - field (fun j => speed (κ j * d)) b) *
      (field (fun j => angle (κ j * d)) a - field (fun j => angle (κ j * d)) b) := by
  have hx : ∀ j, 0 < κ j * d := fun j => mul_pos (hκ j) hd
  have sp : ∀ j, 0 < speed (κ j * d) := fun j => speed_pos (hx j)
  have an : ∀ j, 0 < angle (κ j * d) := fun j => angle_pos (hx j)
  rcases a with a | a | a <;> rcases b with b | b | b <;>
    simp only [field, Sum.elim_inl, Sum.elim_inr] <;>
    nlinarith [pair_order (hx a) (hx b), mul_pos (sp a) (an a), mul_pos (sp a) (an b),
      mul_pos (sp b) (an a), mul_pos (sp b) (an b)]

/-! ### Helpers for the determinant identity -/

private theorem columns_posDef {W E : Matrix m m ℂ} (hE : E * Eᴴ = (2 : ℂ) • (1 - W * Wᴴ)) :
    (columns W E * (columns W E)ᴴ).PosDef := by
  have h4 : (0 : ℂ) < 4 := by
    have h := Complex.zero_lt_real.2 (show (0 : ℝ) < 4 by norm_num)
    exact_mod_cast h
  rw [columns_mul_conjTranspose hE]
  first
    | exact Matrix.PosDef.smul Matrix.PosDef.one h4
    | (rw [Matrix.smul_one_eq_diagonal]; exact Matrix.PosDef.diagonal fun _ => h4)

private theorem cross_eq (W : Matrix m m ℂ) :
    (2 : ℂ) • (1 - W * Wᴴ) = (1 + W) * (1 - W)ᴴ + (1 - W) * (1 + W)ᴴ := by
  rw [conjTranspose_add, conjTranspose_sub, conjTranspose_one, two_smul]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_one]
  abel

/-- The weights `f` are a variable of full type: a bare `Sum.elim` inside `diagonal` makes Lean
choose the product of `CStarMatrix`. -/
private theorem gram_core {W E : Matrix m m ℂ} (hE : E * Eᴴ = (2 : ℂ) • (1 - W * Wᴴ))
    (a b : m → ℂ) (f : m ⊕ m ⊕ m → ℂ) (ha : ∀ j, star (a j) = a j) (hab : ∀ j, a j * b j = 1)
    (hf1 : ∀ j, f (Sum.inl j) = a j) (hf2 : ∀ j, f (Sum.inr (Sum.inl j)) = b j)
    (hf3 : ∀ j, f (Sum.inr (Sum.inr j)) = 1) :
    columns W E * diagonal f * (columns W E)ᴴ =
      ((1 + W) * diagonal a + (1 - W)) * diagonal b * ((1 + W) * diagonal a + (1 - W))ᴴ := by
  have hD : columns W E * diagonal f =
      fromCols ((1 + W) * diagonal a) (fromCols ((1 - W) * diagonal b) E) := by
    ext i (j | j | j)
    · first
        | (simp [columns, mul_diagonal, hf1]; done)
        | (rw [mul_diagonal, hf1, fromCols_apply_inl, mul_diagonal]; rfl)
    · first
        | (simp [columns, mul_diagonal, hf2]; done)
        | (rw [mul_diagonal, hf2, fromCols_apply_inr, fromCols_apply_inl, mul_diagonal]; rfl)
    · first
        | (simp [columns, mul_diagonal, hf3]; done)
        | (rw [mul_diagonal, hf3, mul_one]; rfl)
  have hba : ∀ j, b j * a j = 1 := fun j => by rw [mul_comm, hab]
  have hA : (diagonal a)ᴴ = diagonal a := by
    rw [diagonal_conjTranspose]
    congr 1
    funext j
    exact ha j
  have hAB : diagonal a * diagonal b = (1 : Matrix m m ℂ) := by
    simp [diagonal_mul_diagonal, hab]
  have hBA : diagonal b * diagonal a = (1 : Matrix m m ℂ) := by
    simp [diagonal_mul_diagonal, hba]
  have hABZ : ∀ Z : Matrix m m ℂ, diagonal a * (diagonal b * Z) = Z := fun Z => by
    rw [← Matrix.mul_assoc, hAB, Matrix.one_mul]
  have hBAZ : ∀ Z : Matrix m m ℂ, diagonal b * (diagonal a * Z) = Z := fun Z => by
    rw [← Matrix.mul_assoc, hBA, Matrix.one_mul]
  rw [hD, columns, conjTranspose_fromCols_eq_fromRows_conjTranspose,
    conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows, fromCols_mul_fromRows,
    hE, cross_eq]
  generalize 1 + W = X
  generalize 1 - W = Y
  rw [conjTranspose_add, conjTranspose_mul, hA]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, hABZ, hBAZ]
  abel

private theorem factor_core (W : Matrix m m ℂ) (a q : m → ℂ)
    (haq : ∀ j, a j * (1 + q j) = 1 - q j) :
    ((1 + W) * diagonal a + (1 - W)) * diagonal (fun j => 1 + q j) =
      (2 : ℂ) • (1 - W * diagonal q) := by
  ext i j
  simp only [mul_diagonal, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination ((1 : Matrix m m ℂ) i j + W i j) * haq j

private theorem one_sub_sq' (M : Matrix m m ℂ) : 1 - M * M = (1 - M) * (1 + M) := by
  simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
  abel

/-- One of the two determinants, with `a` on `X`, `b = 1 / a` on `Y` and `q = ± p`. -/
private theorem log_gram_aux {W E : Matrix m m ℂ} (hE : E * Eᴴ = (2 : ℂ) • (1 - W * Wᴴ))
    {Θ : m ⊕ m ⊕ m → ℝ} {s : ℝ} (a b q : m → ℝ)
    (haq : ∀ j, a j * (1 + q j) = 1 - q j) (hab : ∀ j, a j * b j = 1) (hb : ∀ j, 0 < b j)
    (hq : ∀ j, 0 < 1 + q j) (hq' : ∀ j, 0 < 1 - q j)
    (hΘ : ∀ c, Real.exp (2 * s * Θ c) = Sum.elim a (Sum.elim b fun _ => 1) c) :
    ‖(1 - W * diagonal (fun j => (q j : ℂ))).det‖ ≠ 0 ∧
      Real.log ‖(gram (columns W E) Θ s).det‖ + ∑ j, Real.log (1 - q j ^ 2) =
        2 * Fintype.card m * Real.log 2 +
          2 * Real.log ‖(1 - W * diagonal (fun j => (q j : ℂ))).det‖ := by
  have hG : (gram (columns W E) Θ s).det ≠ 0 :=
    (gram_posDef (columns_posDef hE) Θ s).det_pos.ne'
  have hw1 : ∀ j, ((Real.exp (2 * s * Θ (Sum.inl j)) : ℝ) : ℂ) = (a j : ℂ) := fun j =>
    congrArg Complex.ofReal (hΘ (Sum.inl j))
  have hw2 : ∀ j, ((Real.exp (2 * s * Θ (Sum.inr (Sum.inl j))) : ℝ) : ℂ) = (b j : ℂ) := fun j =>
    congrArg Complex.ofReal (hΘ (Sum.inr (Sum.inl j)))
  have hw3 : ∀ j, ((Real.exp (2 * s * Θ (Sum.inr (Sum.inr j))) : ℝ) : ℂ) = 1 := fun j =>
    (congrArg Complex.ofReal (hΘ (Sum.inr (Sum.inr j)))).trans Complex.ofReal_one
  have habC : ∀ j, (a j : ℂ) * (b j : ℂ) = 1 := fun j => by
    rw [← Complex.ofReal_mul, hab j, Complex.ofReal_one]
  have haqC : ∀ j, (a j : ℂ) * (1 + (q j : ℂ)) = 1 - (q j : ℂ) := fun j => by
    exact_mod_cast haq j
  have haC : ∀ j, star (a j : ℂ) = (a j : ℂ) := fun j => Complex.conj_ofReal (a j)
  obtain ⟨Q, hcore, hfac⟩ : ∃ Q : Matrix m m ℂ,
      gram (columns W E) Θ s = Q * diagonal (fun j => (b j : ℂ)) * Qᴴ ∧
      Q * diagonal (fun j => 1 + (q j : ℂ)) =
        (2 : ℂ) • (1 - W * diagonal (fun j => (q j : ℂ))) := by
    refine ⟨(1 + W) * diagonal (fun j => (a j : ℂ)) + (1 - W), ?_, ?_⟩
    · unfold gram
      exact gram_core hE (fun j => (a j : ℂ)) (fun j => (b j : ℂ))
        (fun c => (Real.exp (2 * s * Θ c) : ℂ)) haC habC hw1 hw2 hw3
    · exact factor_core W (fun j => (a j : ℂ)) (fun j => (q j : ℂ)) haqC
  have hdG : (gram (columns W E) Θ s).det = Q.det * (∏ j, (b j : ℂ)) * star Q.det := by
    rw [hcore, det_mul, det_mul, det_diagonal, det_conjTranspose]
  have hdQ : Q.det * ∏ j, (1 + (q j : ℂ)) =
      2 ^ Fintype.card m * (1 - W * diagonal (fun j => (q j : ℂ))).det := by
    have h := congrArg Matrix.det hfac
    rw [det_mul, det_diagonal, det_smul] at h
    exact h
  have hPb : 0 < ∏ j, b j := Finset.prod_pos fun j _ => hb j
  have hPq : 0 < ∏ j, (1 + q j) := Finset.prod_pos fun j _ => hq j
  have eb : ∏ j, ‖(b j : ℂ)‖ = ∏ j, b j :=
    Finset.prod_congr rfl fun j _ => by
      rw [Complex.norm_real, Real.norm_of_nonneg (hb j).le]
  have eq' : ∏ j, ‖1 + (q j : ℂ)‖ = ∏ j, (1 + q j) :=
    Finset.prod_congr rfl fun j _ => by
      have h : (1 + (q j : ℂ)) = ((1 + q j : ℝ) : ℂ) := by push_cast; rfl
      rw [h, Complex.norm_real, Real.norm_of_nonneg (hq j).le]
  have nG : ‖(gram (columns W E) Θ s).det‖ = ‖Q.det‖ * (∏ j, b j) * ‖Q.det‖ := by
    rw [hdG, norm_mul, norm_mul, norm_star, norm_prod, eb]
  have nQ : ‖Q.det‖ * ∏ j, (1 + q j) =
      2 ^ Fintype.card m * ‖(1 - W * diagonal (fun j => (q j : ℂ))).det‖ := by
    have h := congrArg norm hdQ
    rw [norm_mul, norm_mul, norm_prod, norm_pow, eq', Complex.norm_two] at h
    exact h
  have hQ : Q.det ≠ 0 := by
    intro h
    apply hG
    rw [hdG, h, zero_mul, zero_mul]
  have hQn : ‖Q.det‖ ≠ 0 := norm_ne_zero_iff.2 hQ
  have hN : ‖(1 - W * diagonal (fun j => (q j : ℂ))).det‖ ≠ 0 := by
    intro h
    rw [h, mul_zero] at nQ
    exact mul_ne_zero hQn hPq.ne' nQ
  have h2c : (2 : ℝ) ^ Fintype.card m ≠ 0 := pow_ne_zero _ two_ne_zero
  have lPb : Real.log (∏ j, b j) = ∑ j, Real.log (b j) :=
    Real.log_prod fun j _ => (hb j).ne'
  have lPq : Real.log (∏ j, (1 + q j)) = ∑ j, Real.log (1 + q j) :=
    Real.log_prod fun j _ => (hq j).ne'
  have lG : Real.log ‖(gram (columns W E) Θ s).det‖ =
      2 * Real.log ‖Q.det‖ + ∑ j, Real.log (b j) := by
    rw [nG, Real.log_mul (mul_ne_zero hQn hPb.ne') hQn, Real.log_mul hQn hPb.ne', lPb]
    ring
  have lQ : Real.log ‖Q.det‖ + ∑ j, Real.log (1 + q j) =
      Fintype.card m * Real.log 2 +
        Real.log ‖(1 - W * diagonal (fun j => (q j : ℂ))).det‖ := by
    have h := congrArg Real.log nQ
    rw [Real.log_mul hQn hPq.ne', Real.log_mul h2c hN, lPq, Real.log_pow] at h
    exact h
  have hs : ∑ j, Real.log (b j) + ∑ j, Real.log (1 - q j ^ 2) =
      2 * ∑ j, Real.log (1 + q j) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e1 : b j * (1 - q j) = 1 + q j := by
      linear_combination (1 + q j) * hab j - b j * haq j
    have h1 : Real.log (b j) + Real.log (1 - q j) = Real.log (1 + q j) := by
      rw [← Real.log_mul (hb j).ne' (hq' j).ne', e1]
    have e2 : 1 - q j ^ 2 = (1 - q j) * (1 + q j) := by ring
    have h2 : Real.log (1 - q j ^ 2) = Real.log (1 - q j) + Real.log (1 + q j) := by
      rw [e2, Real.log_mul (hq' j).ne' (hq j).ne']
    linarith
  refine ⟨hN, ?_⟩
  rw [lG]
  linarith

private theorem tanh_half (x : ℝ) :
    Real.tanh (x / 2) * (1 + Real.exp (-x)) = 1 - Real.exp (-x) := by
  have hcs : Real.cosh (x / 2) ^ 2 - Real.sinh (x / 2) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
  have he : Real.exp (-x) = (Real.cosh (x / 2) - Real.sinh (x / 2)) ^ 2 := by
    rw [Real.cosh_sub_sinh, sq, ← Real.exp_add]
    congr 1
    ring
  rw [he, Real.tanh_eq_sinh_div_cosh, div_mul_eq_mul_div, div_eq_iff (Real.cosh_pos _).ne']
  linear_combination (Real.cosh (x / 2) - Real.sinh (x / 2)) * hcs

private theorem exp_neg_two_angle {x : ℝ} (hx : 0 < x) :
    Real.exp (-(2 * angle x)) = Real.tanh (x / 2) := by
  have h : -(2 * angle x) = Real.log (Real.tanh (x / 2)) := by
    unfold angle
    ring
  rw [h, Real.exp_log (tanh_half_pos hx)]

private theorem exp_two_angle {x : ℝ} (hx : 0 < x) :
    Real.exp (2 * angle x) = (Real.tanh (x / 2))⁻¹ := by
  rw [← exp_neg_two_angle hx, ← Real.exp_neg, neg_neg]

/-- Step 5: the difference to ideal mirrors as a sum of two logarithms of positive determinants. -/
theorem log_det_eq_gram {W E : Matrix m m ℂ} (hE : E * Eᴴ = (2 : ℂ) • (1 - W * Wᴴ)) {κ : m → ℝ}
    (hκ : ∀ j, 0 < κ j) {d : ℝ} (hd : 0 < d) :
    Real.log ‖(1 - W * diagonal (fun j => (Real.exp (-(κ j * d)) : ℂ)) *
        (W * diagonal (fun j => (Real.exp (-(κ j * d)) : ℂ)))).det‖
      - ∑ j, Real.log (1 - Real.exp (-(2 * κ j * d))) =
    (Real.log ‖(gram (columns W E) (field fun j => angle (κ j * d)) 1).det‖ +
      Real.log ‖(gram (columns W E) (field fun j => angle (κ j * d)) (-1)).det‖) / 2
      - 2 * Fintype.card m * Real.log 2 := by
  have hx : ∀ j, 0 < κ j * d := fun j => mul_pos (hκ j) hd
  have hp0 : ∀ j, 0 < Real.exp (-(κ j * d)) := fun j => Real.exp_pos _
  have hp1 : ∀ j, Real.exp (-(κ j * d)) < 1 := fun j =>
    Real.exp_lt_one_iff.2 (neg_lt_zero.2 (hx j))
  have ht0 : ∀ j, 0 < Real.tanh (κ j * d / 2) := fun j => tanh_half_pos (hx j)
  have ha1 : ∀ j, 0 < 1 + Real.exp (-(κ j * d)) := fun j => by linarith [hp0 j]
  have ha2 : ∀ j, 0 < 1 - Real.exp (-(κ j * d)) := fun j => by linarith [hp1 j]
  have hb1 : ∀ j, 0 < 1 + -Real.exp (-(κ j * d)) := fun j => by linarith [hp1 j]
  have hb2 : ∀ j, 0 < 1 - -Real.exp (-(κ j * d)) := fun j => by linarith [hp0 j]
  have hq1 : ∀ j, Real.tanh (κ j * d / 2) * (1 + Real.exp (-(κ j * d))) =
      1 - Real.exp (-(κ j * d)) := fun j => tanh_half (κ j * d)
  have hq2 : ∀ j, (Real.tanh (κ j * d / 2))⁻¹ * (1 + -Real.exp (-(κ j * d))) =
      1 - -Real.exp (-(κ j * d)) := fun j => by
    have h : 1 + -Real.exp (-(κ j * d)) =
        Real.tanh (κ j * d / 2) * (1 + Real.exp (-(κ j * d))) := by
      rw [hq1 j]
      ring
    rw [h, inv_mul_cancel_left₀ (ht0 j).ne']
    ring
  have hi1 : ∀ j, Real.tanh (κ j * d / 2) * (Real.tanh (κ j * d / 2))⁻¹ = 1 := fun j =>
    mul_inv_cancel₀ (ht0 j).ne'
  have hi2 : ∀ j, (Real.tanh (κ j * d / 2))⁻¹ * Real.tanh (κ j * d / 2) = 1 := fun j =>
    inv_mul_cancel₀ (ht0 j).ne'
  have hT1 : ∀ c, Real.exp (2 * 1 * field (fun j => angle (κ j * d)) c) =
      Sum.elim (fun j => Real.tanh (κ j * d / 2))
        (Sum.elim (fun j => (Real.tanh (κ j * d / 2))⁻¹) fun _ => 1) c := by
    rintro (j | j | j)
    · simp only [field, Sum.elim_inl]
      rw [← exp_neg_two_angle (hx j)]
      congr 1
      ring
    · simp only [field, Sum.elim_inl, Sum.elim_inr]
      rw [← exp_two_angle (hx j)]
      congr 1
      ring
    · simp [field]
  have hT2 : ∀ c, Real.exp (2 * (-1) * field (fun j => angle (κ j * d)) c) =
      Sum.elim (fun j => (Real.tanh (κ j * d / 2))⁻¹)
        (Sum.elim (fun j => Real.tanh (κ j * d / 2)) fun _ => 1) c := by
    rintro (j | j | j)
    · simp only [field, Sum.elim_inl]
      rw [← exp_two_angle (hx j)]
      congr 1
      ring
    · simp only [field, Sum.elim_inl, Sum.elim_inr]
      rw [← exp_neg_two_angle (hx j)]
      congr 1
      ring
    · simp [field]
  obtain ⟨n1, h1⟩ := log_gram_aux hE (Θ := field fun j => angle (κ j * d)) (s := 1)
    (fun j => Real.tanh (κ j * d / 2)) (fun j => (Real.tanh (κ j * d / 2))⁻¹)
    (fun j => Real.exp (-(κ j * d))) hq1 hi1 (fun j => inv_pos.2 (ht0 j)) ha1 ha2 hT1
  obtain ⟨n2, h2⟩ := log_gram_aux hE (Θ := field fun j => angle (κ j * d)) (s := -1)
    (fun j => (Real.tanh (κ j * d / 2))⁻¹) (fun j => Real.tanh (κ j * d / 2))
    (fun j => -Real.exp (-(κ j * d))) hq2 hi2 ht0 hb1 hb2 hT2
  have hfacM : 1 - W * diagonal (fun j => (Real.exp (-(κ j * d)) : ℂ)) *
        (W * diagonal (fun j => (Real.exp (-(κ j * d)) : ℂ))) =
      (1 - W * diagonal (fun j => (Real.exp (-(κ j * d)) : ℂ))) *
        (1 - W * diagonal (fun j => ((-Real.exp (-(κ j * d)) : ℝ) : ℂ))) := by
    have hn : diagonal (fun j => ((-Real.exp (-(κ j * d)) : ℝ) : ℂ)) =
        -diagonal (fun j => (Real.exp (-(κ j * d)) : ℂ)) := by
      rw [Matrix.diagonal_neg]
      congr 1
      funext j
      exact Complex.ofReal_neg _
    rw [hn, Matrix.mul_neg, sub_neg_eq_add]
    exact one_sub_sq' _
  have s1 : ∑ j, Real.log (1 - Real.exp (-(2 * κ j * d))) =
      ∑ j, Real.log (1 - Real.exp (-(κ j * d)) ^ 2) :=
    Finset.sum_congr rfl fun j _ => by
      have h : Real.exp (-(2 * κ j * d)) = Real.exp (-(κ j * d)) ^ 2 := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      rw [h]
  have s2 : ∑ j, Real.log (1 - (-Real.exp (-(κ j * d))) ^ 2) =
      ∑ j, Real.log (1 - Real.exp (-(κ j * d)) ^ 2) :=
    Finset.sum_congr rfl fun j _ => by rw [neg_sq]
  rw [s2] at h2
  rw [hfacM, det_mul, norm_mul, Real.log_mul n1 n2, s1]
  linarith

private theorem meanField_const_mul (A : Matrix m (m ⊕ m ⊕ m) ℂ) (Θ w : m ⊕ m ⊕ m → ℝ)
    (r s : ℝ) : meanField A Θ (fun a => r * w a) s = r * meanField A Θ w s := by
  unfold meanField
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => mul_assoc _ _ _

/-- Step 8: `D' = -(k(1) - k(-1)) / d`. -/
theorem hasDerivAt_attraction {W E : Matrix m m ℂ} (hE : E * Eᴴ = (2 : ℂ) • (1 - W * Wᴴ)) {κ : m → ℝ}
    (hκ : ∀ j, 0 < κ j) {d : ℝ} (hd : 0 < d) :
    HasDerivAt (fun x => Real.log ‖(1 - W * diagonal (fun j => (Real.exp (-(κ j * x)) : ℂ)) *
        (W * diagonal (fun j => (Real.exp (-(κ j * x)) : ℂ)))).det‖
      - ∑ j, Real.log (1 - Real.exp (-(2 * κ j * x))))
      (-(meanField (columns W E) (field fun j => angle (κ j * d)) (field fun j => speed (κ j * d)) 1 -
        meanField (columns W E) (field fun j => angle (κ j * d)) (field fun j => speed (κ j * d)) (-1)) / d) d := by
  have hΘ : ∀ a : m ⊕ m ⊕ m, HasDerivAt (fun x => field (fun j => angle (κ j * x)) a)
      (-(1 / d) * field (fun j => speed (κ j * d)) a) d := by
    rintro (j | j | j)
    · have h : HasDerivAt (fun x => -angle (κ j * x)) (-(-(speed (κ j * d) / d))) d :=
        (hasDerivAt_angle (hκ j) hd).neg
      have h' : HasDerivAt (fun x => -angle (κ j * x)) (-(1 / d) * -speed (κ j * d)) d :=
        h.congr_deriv (by ring)
      exact h'
    · have h' : HasDerivAt (fun x => angle (κ j * x)) (-(1 / d) * speed (κ j * d)) d :=
        (hasDerivAt_angle (hκ j) hd).congr_deriv (by ring)
      exact h'
    · have h' : HasDerivAt (fun _ : ℝ => (0 : ℝ)) (-(1 / d) * 0) d :=
        (hasDerivAt_const d (0 : ℝ)).congr_deriv (by ring)
      exact h'
  have H1 : HasDerivAt
      (fun x => Real.log ‖(gram (columns W E) (field fun j => angle (κ j * x)) 1).det‖)
      (2 * 1 * meanField (columns W E) (field fun j => angle (κ j * d))
        (fun a => -(1 / d) * field (fun j => speed (κ j * d)) a) 1) d :=
    hasDerivAt_log_det_gram (Θ := fun x => field fun j => angle (κ j * x))
      (columns_posDef hE) hΘ 1
  have H2 : HasDerivAt
      (fun x => Real.log ‖(gram (columns W E) (field fun j => angle (κ j * x)) (-1)).det‖)
      (2 * (-1) * meanField (columns W E) (field fun j => angle (κ j * d))
        (fun a => -(1 / d) * field (fun j => speed (κ j * d)) a) (-1)) d :=
    hasDerivAt_log_det_gram (Θ := fun x => field fun j => angle (κ j * x))
      (columns_posDef hE) hΘ (-1)
  have H : HasDerivAt
      (fun x => (Real.log ‖(gram (columns W E) (field fun j => angle (κ j * x)) 1).det‖ +
        Real.log ‖(gram (columns W E) (field fun j => angle (κ j * x)) (-1)).det‖) / 2
        - 2 * Fintype.card m * Real.log 2)
      ((2 * 1 * meanField (columns W E) (field fun j => angle (κ j * d))
          (fun a => -(1 / d) * field (fun j => speed (κ j * d)) a) 1 +
        2 * (-1) * meanField (columns W E) (field fun j => angle (κ j * d))
          (fun a => -(1 / d) * field (fun j => speed (κ j * d)) a) (-1)) / 2) d :=
    ((H1.add H2).div_const 2).sub_const _
  refine (H.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [meanField_const_mul, meanField_const_mul]
    ring
  · filter_upwards [Ioi_mem_nhds hd] with x hx
    exact log_det_eq_gram hE hκ hx

end Core

end CasimirCeiling
