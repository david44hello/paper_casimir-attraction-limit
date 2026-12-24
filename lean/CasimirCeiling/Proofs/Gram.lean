-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CasimirCeiling.Proofs.Loewner

/-!
# Weights with negative correlations

Step 6 of Theorem 3.2: `K(s)` is the projection on the row space of `A e^{sΘ}`, and the derivative of
`∑_a w_a K_aa(s)` is `∑_{ab} |K_ab|² (w_a - w_b) (Θ_a - Θ_b)`.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace CasimirCeiling

section Algebra
variable {m c R : Type*} [Fintype m] [DecidableEq m] [Fintype c] [DecidableEq c]
  [CommRing R] [StarRing R]

/-- The general form of `proj`: any matrix `S` for `G⁻¹`, any diagonal `f` for `e^{sΘ}`. -/
private def pj (A : Matrix m c R) (S : Matrix m m R) (f : c → R) : Matrix c c R :=
  diagonal f * Aᴴ * S * A * diagonal f

private theorem sandwich_apply (A : Matrix m c R) (v : c → R) (i j : m) :
    (A * diagonal v * Aᴴ) i j = ∑ a, A i a * v a * star (A j a) := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]

private theorem pj_apply (A : Matrix m c R) (S : Matrix m m R) (f : c → R) (a b : c) :
    pj A S f a b = f a * (Aᴴ * S * A) a b * f b := by
  have h : pj A S f = diagonal f * (Aᴴ * S * A) * diagonal f := by
    unfold pj
    simp only [Matrix.mul_assoc]
  rw [h, Matrix.mul_diagonal, Matrix.diagonal_mul]

private theorem gtrace_one (A : Matrix m c R) (S : Matrix m m R) (f u : c → R) :
    (S * (A * diagonal (fun a => u a * (f a * f a)) * Aᴴ)).trace = ∑ a, u a * pj A S f a a := by
  have h : S * (A * diagonal (fun a => u a * (f a * f a)) * Aᴴ)
      = (S * A) * (diagonal (fun a => u a * (f a * f a)) * Aᴴ) := by
    simp only [Matrix.mul_assoc]
  have h' : diagonal (fun a => u a * (f a * f a)) * Aᴴ * (S * A)
      = diagonal (fun a => u a * (f a * f a)) * (Aᴴ * S * A) := by
    simp only [Matrix.mul_assoc]
  rw [h, Matrix.trace_mul_comm, h', Matrix.trace]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.diag_apply, Matrix.diagonal_mul, pj_apply]
  ring

private theorem gtrace_two (A : Matrix m c R) (S : Matrix m m R) (f u u' : c → R) :
    (S * (A * diagonal (fun a => u a * (f a * f a)) * Aᴴ) *
        (S * (A * diagonal (fun a => u' a * (f a * f a)) * Aᴴ))).trace
      = ∑ a, ∑ b, u a * u' b * (pj A S f a b * pj A S f b a) := by
  have h : S * (A * diagonal (fun a => u a * (f a * f a)) * Aᴴ) *
        (S * (A * diagonal (fun a => u' a * (f a * f a)) * Aᴴ))
      = (S * A) * (diagonal (fun a => u a * (f a * f a)) *
          ((Aᴴ * S * A) * (diagonal (fun a => u' a * (f a * f a)) * Aᴴ))) := by
    simp only [Matrix.mul_assoc]
  have h' : diagonal (fun a => u a * (f a * f a)) *
          ((Aᴴ * S * A) * (diagonal (fun a => u' a * (f a * f a)) * Aᴴ)) * (S * A)
      = diagonal (fun a => u a * (f a * f a)) *
          ((Aᴴ * S * A) * (diagonal (fun a => u' a * (f a * f a)) * (Aᴴ * S * A))) := by
    simp only [Matrix.mul_assoc]
  rw [h, Matrix.trace_mul_comm, h', Matrix.trace]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.diag_apply, Matrix.diagonal_mul, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.diagonal_mul, pj_apply, pj_apply]
  ring

private theorem pj_diag (A : Matrix m c R) (S : Matrix m m R) (f : c → R)
    (h : S * (A * diagonal (fun a => f a * f a) * Aᴴ) = 1) (a : c) :
    pj A S f a a = ∑ b, pj A S f a b * pj A S f b a := by
  have h1 : (Aᴴ * S * A) * (diagonal (fun a => f a * f a) * (Aᴴ * S * A)) = Aᴴ * S * A := by
    calc (Aᴴ * S * A) * (diagonal (fun a => f a * f a) * (Aᴴ * S * A))
        = Aᴴ * (S * (A * diagonal (fun a => f a * f a) * Aᴴ)) * (S * A) := by
          simp only [Matrix.mul_assoc]
      _ = Aᴴ * S * A := by
          rw [h, Matrix.mul_one, Matrix.mul_assoc]
  have h2 : (Aᴴ * S * A) a a
      = ∑ b, (Aᴴ * S * A) a b * ((f b * f b) * (Aᴴ * S * A) b a) := by
    have h3 := congrFun (congrFun h1 a) a
    rw [Matrix.mul_apply] at h3
    rw [← h3]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.diagonal_mul]
  rw [pj_apply, h2, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [pj_apply, pj_apply]
  ring

private theorem pj_symm (A : Matrix m c R) (S : Matrix m m R) (f : c → R) (hS : Sᴴ = S)
    (hf : ∀ a, star (f a) = f a) (a b : c) : pj A S f b a = star (pj A S f a b) := by
  have h1 : (Aᴴ * S * A)ᴴ = Aᴴ * S * A := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hS, Matrix.mul_assoc]
  have h2 : star ((Aᴴ * S * A) a b) = (Aᴴ * S * A) b a := by
    rw [← Matrix.conjTranspose_apply, h1]
  rw [pj_apply, pj_apply, star_mul', star_mul', hf, hf, h2]
  ring

private theorem inv_step {X Y Gt Gs Bt Bs : Matrix m m R} (hX : X * Gt = 1)
    (hY : Gs * Y = 1) : X * (Bt - Bs) - X * (Gt - Gs) * (Y * Bs) = X * Bt - Y * Bs := by
  have h : X * Gs * (Y * Bs) = X * Bs := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Gs, hY, Matrix.one_mul]
  rw [Matrix.mul_sub X Bt, Matrix.mul_sub X Gt, hX, Matrix.sub_mul, Matrix.one_mul, h]
  abel

private theorem sum_identity (N : c → c → R) (hN : ∀ a b, N a b = N b a) (w Θ : c → R) :
    ∑ a, w a * (2 * Θ a) * ∑ b, N a b - ∑ a, ∑ b, 2 * Θ a * w b * N a b
      = ∑ a, ∑ b, N a b * ((w a - w b) * (Θ a - Θ b)) := by
  have h1 : ∑ a, ∑ b, N a b * (w b * Θ b) = ∑ a, ∑ b, N a b * (w a * Θ a) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hN]
  have h2 : ∑ a, ∑ b, N a b * (w a * Θ b) = ∑ a, ∑ b, N a b * (w b * Θ a) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hN]
  have h3 : ∑ a, ∑ b, N a b * ((w a - w b) * (Θ a - Θ b))
      = ∑ a, ∑ b, N a b * (w a * Θ a) - ∑ a, ∑ b, N a b * (w a * Θ b)
        - ∑ a, ∑ b, N a b * (w b * Θ a) + ∑ a, ∑ b, N a b * (w b * Θ b) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have h4 : ∑ a, w a * (2 * Θ a) * ∑ b, N a b = 2 * ∑ a, ∑ b, N a b * (w a * Θ a) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have h5 : ∑ a, ∑ b, 2 * Θ a * w b * N a b = 2 * ∑ a, ∑ b, N a b * (w b * Θ a) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [h3, h1, h2, h4, h5]
  ring

end Algebra

section Calculus
open scoped Topology
variable {m c : Type*} [Fintype m] [DecidableEq m] [Fintype c] [DecidableEq c]

private theorem hasDerivAt_sandwich (A : Matrix m c ℂ) {v : ℝ → c → ℂ} {v' : c → ℂ} {d : ℝ}
    (h : ∀ a, HasDerivAt (fun x => v x a) (v' a) d) (i j : m) :
    HasDerivAt (fun x => (A * diagonal (v x) * Aᴴ) i j) ((A * diagonal v' * Aᴴ) i j) d := by
  simp only [sandwich_apply]
  exact HasDerivAt.fun_sum fun a _ => ((h a).const_mul (A i a)).mul_const (star (A j a))

private theorem tendsto_slope_matrix {M : ℝ → Matrix m m ℂ} {M' : Matrix m m ℂ} {s : ℝ}
    (h : ∀ i j, HasDerivAt (fun x => M x i j) (M' i j) s) :
    Filter.Tendsto (fun t => (t - s)⁻¹ • (M t - M s)) (𝓝[≠] s) (𝓝 M') := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  refine (hasDerivAt_iff_tendsto_slope.1 (h i j)).congr fun t => ?_
  exact slope_def_module _ _ _

private theorem tendsto_inv_matrix {G : ℝ → Matrix m m ℂ} (hc : Continuous G) {s : ℝ}
    (hdet : (G s).det ≠ 0) :
    Filter.Tendsto (fun t => (G t)⁻¹) (𝓝 s) (𝓝 (G s)⁻¹) := by
  have h0 : Filter.Tendsto (fun t => (G t).det) (𝓝 s) (𝓝 (G s).det) :=
    hc.matrix_det.tendsto s
  have h1 : Filter.Tendsto (fun t => ((G t).det)⁻¹) (𝓝 s) (𝓝 ((G s).det)⁻¹) := h0.inv₀ hdet
  have h2 : Filter.Tendsto (fun t => (G t).adjugate) (𝓝 s) (𝓝 (G s).adjugate) :=
    hc.matrix_adjugate.tendsto s
  have h3 : ∀ t, ((G t).det)⁻¹ • (G t).adjugate = (G t)⁻¹ := fun t => by
    rw [Matrix.inv_def (G t), Ring.inverse_eq_inv]
  have h4 : Filter.Tendsto (fun t => ((G t).det)⁻¹ • (G t).adjugate) (𝓝 s)
      (𝓝 (((G s).det)⁻¹ • (G s).adjugate)) := h1.smul h2
  rw [h3 s] at h4
  exact h4.congr h3

/-- `(Re Tr (G⁻¹ B))' = Re Tr (G⁻¹ B' - G⁻¹ G' G⁻¹ B)`. -/
private theorem hasDerivAt_trace_inv {G B : ℝ → Matrix m m ℂ} {G' B' : Matrix m m ℂ} {s : ℝ}
    (hG : ∀ i j, HasDerivAt (fun x => G x i j) (G' i j) s)
    (hB : ∀ i j, HasDerivAt (fun x => B x i j) (B' i j) s)
    (hc : Continuous G) (hdet : ∀ t, (G t).det ≠ 0) :
    HasDerivAt (fun t => ((G t)⁻¹ * B t).trace.re)
      ((G s)⁻¹ * B' - (G s)⁻¹ * G' * ((G s)⁻¹ * B s)).trace.re s := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hi : Filter.Tendsto (fun t => (G t)⁻¹) (𝓝[≠] s) (𝓝 (G s)⁻¹) :=
    (tendsto_inv_matrix hc (hdet s)).mono_left nhdsWithin_le_nhds
  have h1 := hi.mul (tendsto_slope_matrix hB)
  have h2 := (hi.mul (tendsto_slope_matrix hG)).mul_const ((G s)⁻¹ * B s)
  have h3 := h1.sub h2
  have hcont : Continuous fun X : Matrix m m ℂ => X.trace.re :=
    Complex.continuous_re.comp (Continuous.matrix_trace continuous_id)
  have h4 : Filter.Tendsto
      (fun t => ((G t)⁻¹ * ((t - s)⁻¹ • (B t - B s))
        - (G t)⁻¹ * ((t - s)⁻¹ • (G t - G s)) * ((G s)⁻¹ * B s)).trace.re) (𝓝[≠] s)
      (𝓝 ((G s)⁻¹ * B' - (G s)⁻¹ * G' * ((G s)⁻¹ * B s)).trace.re) :=
    (hcont.tendsto _).comp h3
  refine h4.congr fun t => ?_
  have hX : (G t)⁻¹ * G t = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hdet t))
  have hY : G s * (G s)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hdet s))
  have key : (G t)⁻¹ * ((t - s)⁻¹ • (B t - B s))
        - (G t)⁻¹ * ((t - s)⁻¹ • (G t - G s)) * ((G s)⁻¹ * B s)
      = (t - s)⁻¹ • ((G t)⁻¹ * B t - (G s)⁻¹ * B s) := by
    rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, inv_step hX hY]
  rw [key, Matrix.trace_smul, Matrix.trace_sub, Complex.smul_re, Complex.sub_re]
  exact (slope_def_module (fun t => ((G t)⁻¹ * B t).trace.re) s t).symm

end Calculus

section Weights
variable {m c : Type*} [Fintype m] [DecidableEq m] [Fintype c] [DecidableEq c]

/-- `G(s) = A e^{2sΘ} Aᴴ`. -/
noncomputable def gram (A : Matrix m c ℂ) (Θ : c → ℝ) (s : ℝ) : Matrix m m ℂ :=
  A * diagonal (fun a => (Real.exp (2 * s * Θ a) : ℂ)) * Aᴴ

/-- `K(s) = e^{sΘ} Aᴴ G(s)⁻¹ A e^{sΘ}`, the projection on the row space of `A e^{sΘ}`. -/
noncomputable def proj (A : Matrix m c ℂ) (Θ : c → ℝ) (s : ℝ) : Matrix c c ℂ :=
  diagonal (fun a => (Real.exp (s * Θ a) : ℂ)) * Aᴴ * (gram A Θ s)⁻¹ * A *
    diagonal (fun a => (Real.exp (s * Θ a) : ℂ))

/-- `k(s) = ∑_a w_a K_aa(s)`. -/
noncomputable def meanField (A : Matrix m c ℂ) (Θ w : c → ℝ) (s : ℝ) : ℝ :=
  ∑ a, w a * (proj A Θ s a a).re

theorem gram_posDef {A : Matrix m c ℂ} (hA : (A * Aᴴ).PosDef) (Θ : c → ℝ) (s : ℝ) :
    (gram A Θ s).PosDef := by
  have hinj : Function.Injective A.vecMul := by
    intro x y hxy
    have hxy' : x ᵥ* A = y ᵥ* A := hxy
    have h : x ᵥ* (A * Aᴴ) = y ᵥ* (A * Aᴴ) := by
      rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hxy']
    exact Matrix.vecMul_injective_of_isUnit hA.isUnit h
  have hd : (diagonal (fun a : c => ((Real.exp (2 * s * Θ a) : ℝ) : ℂ))).PosDef :=
    Matrix.PosDef.diagonal fun a => Complex.zero_lt_real.2 (Real.exp_pos _)
  unfold gram
  exact hd.mul_mul_conjTranspose_same hinj

private theorem gram_isUnit_det {A : Matrix m c ℂ} (hA : (A * Aᴴ).PosDef) (Θ : c → ℝ) (s : ℝ) :
    IsUnit (gram A Θ s).det :=
  (Matrix.isUnit_iff_isUnit_det _).1 (gram_posDef hA Θ s).isUnit

/-- The diagonal of `e^{sΘ}` as complex numbers. -/
private noncomputable def ef (Θ : c → ℝ) (s : ℝ) (a : c) : ℂ := ((Real.exp (s * Θ a) : ℝ) : ℂ)

/-- `A u e^{2sΘ} Aᴴ` for a real weight `u`. -/
private noncomputable def wgram (A : Matrix m c ℂ) (Θ u : c → ℝ) (s : ℝ) : Matrix m m ℂ :=
  A * diagonal (fun a => (u a : ℂ) * (ef Θ s a * ef Θ s a)) * Aᴴ

omit [Fintype c] [DecidableEq c] in
private theorem ef_sq (Θ : c → ℝ) (s : ℝ) (a : c) :
    ef Θ s a * ef Θ s a = ((Real.exp (2 * s * Θ a) : ℝ) : ℂ) := by
  have h : 2 * s * Θ a = s * Θ a + s * Θ a := by ring
  rw [h, Real.exp_add, Complex.ofReal_mul]
  rfl

omit [Fintype c] [DecidableEq c] in
private theorem ef_star (Θ : c → ℝ) (s : ℝ) (a : c) : star (ef Θ s a) = ef Θ s a :=
  Complex.conj_ofReal _

omit [Fintype m] [DecidableEq m] in
private theorem gram_eq (A : Matrix m c ℂ) (Θ : c → ℝ) (s : ℝ) :
    gram A Θ s = A * diagonal (fun a => ef Θ s a * ef Θ s a) * Aᴴ := by
  have h : (fun a => ef Θ s a * ef Θ s a) = fun a => ((Real.exp (2 * s * Θ a) : ℝ) : ℂ) :=
    funext fun a => ef_sq Θ s a
  rw [h]
  rfl

private theorem proj_eq (A : Matrix m c ℂ) (Θ : c → ℝ) (s : ℝ) :
    proj A Θ s = pj A (gram A Θ s)⁻¹ (ef Θ s) := rfl

private theorem trace_wgram (A : Matrix m c ℂ) (Θ u : c → ℝ) (s : ℝ) :
    ((gram A Θ s)⁻¹ * wgram A Θ u s).trace = ∑ a, (u a : ℂ) * proj A Θ s a a :=
  gtrace_one A (gram A Θ s)⁻¹ (ef Θ s) (fun a => (u a : ℂ))

private theorem trace_wgram_two (A : Matrix m c ℂ) (Θ u u' : c → ℝ) (s : ℝ) :
    ((gram A Θ s)⁻¹ * wgram A Θ u s * ((gram A Θ s)⁻¹ * wgram A Θ u' s)).trace
      = ∑ a, ∑ b, (u a : ℂ) * (u' b : ℂ) * (proj A Θ s a b * proj A Θ s b a) :=
  gtrace_two A (gram A Θ s)⁻¹ (ef Θ s) (fun a => (u a : ℂ)) (fun a => (u' a : ℂ))

private theorem re_trace_wgram (A : Matrix m c ℂ) (Θ u : c → ℝ) (s : ℝ) :
    ((gram A Θ s)⁻¹ * wgram A Θ u s).trace.re = meanField A Θ u s := by
  rw [trace_wgram, Complex.re_sum]
  unfold meanField
  exact Finset.sum_congr rfl fun a _ => Complex.re_ofReal_mul _ _

private theorem proj_star {A : Matrix m c ℂ} (hA : (A * Aᴴ).PosDef) (Θ : c → ℝ) (s : ℝ)
    (a b : c) : proj A Θ s b a = star (proj A Θ s a b) :=
  pj_symm A (gram A Θ s)⁻¹ (ef Θ s) (gram_posDef hA Θ s).inv.isHermitian.eq (ef_star Θ s) a b

private theorem proj_prod {A : Matrix m c ℂ} (hA : (A * Aᴴ).PosDef) (Θ : c → ℝ) (s : ℝ)
    (a b : c) : proj A Θ s a b * proj A Θ s b a = ((‖proj A Θ s a b‖ ^ 2 : ℝ) : ℂ) := by
  rw [proj_star hA Θ s a b, Complex.ofReal_pow]
  exact Complex.mul_conj' _

private theorem proj_norm_symm {A : Matrix m c ℂ} (hA : (A * Aᴴ).PosDef) (Θ : c → ℝ) (s : ℝ)
    (a b : c) : ‖proj A Θ s a b‖ ^ 2 = ‖proj A Θ s b a‖ ^ 2 := by
  rw [proj_star hA Θ s a b, norm_star]

private theorem proj_diag {A : Matrix m c ℂ} (hA : (A * Aᴴ).PosDef) (Θ : c → ℝ) (s : ℝ)
    (a : c) : proj A Θ s a a = ((∑ b, ‖proj A Θ s a b‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : (gram A Θ s)⁻¹ * (A * diagonal (fun a => ef Θ s a * ef Θ s a) * Aᴴ) = 1 := by
    rw [← gram_eq A Θ s]
    exact Matrix.nonsing_inv_mul _ (gram_isUnit_det hA Θ s)
  have h : proj A Θ s a a = ∑ b, proj A Θ s a b * proj A Θ s b a :=
    pj_diag A (gram A Θ s)⁻¹ (ef Θ s) h1 a
  rw [h, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun b _ => proj_prod hA Θ s a b

omit [Fintype c] [DecidableEq c] in
private theorem hasDerivAt_ef_sq (Θ : c → ℝ) (a : c) (s : ℝ) :
    HasDerivAt (fun t => ef Θ t a * ef Θ t a)
      (((2 * Θ a : ℝ) : ℂ) * (ef Θ s a * ef Θ s a)) s := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * t * Θ a) (2 * Θ a) s :=
    (((hasDerivAt_id' s).const_mul (2 : ℝ)).mul_const (Θ a)).congr_deriv (by ring)
  have h2 := h1.exp.ofReal_comp
  have h3 : (fun t => ef Θ t a * ef Θ t a) = fun t => ((Real.exp (2 * t * Θ a) : ℝ) : ℂ) :=
    funext fun t => ef_sq Θ t a
  rw [h3, ef_sq]
  refine h2.congr_deriv ?_
  rw [Complex.ofReal_mul (Real.exp _)]
  exact mul_comm _ _

private theorem hasDerivAt_gram (A : Matrix m c ℂ) (Θ : c → ℝ) (s : ℝ) (i j : m) :
    HasDerivAt (fun t => gram A Θ t i j) (wgram A Θ (fun a => 2 * Θ a) s i j) s := by
  simp only [gram_eq]
  exact hasDerivAt_sandwich A (v := fun t a => ef Θ t a * ef Θ t a)
    (v' := fun a => ((2 * Θ a : ℝ) : ℂ) * (ef Θ s a * ef Θ s a))
    (fun a => hasDerivAt_ef_sq Θ a s) i j

private theorem hasDerivAt_wgram (A : Matrix m c ℂ) (Θ u : c → ℝ) (s : ℝ) (i j : m) :
    HasDerivAt (fun t => wgram A Θ u t i j) (wgram A Θ (fun a => u a * (2 * Θ a)) s i j) s := by
  have h : ∀ a, HasDerivAt (fun t => (u a : ℂ) * (ef Θ t a * ef Θ t a))
      (((u a * (2 * Θ a) : ℝ) : ℂ) * (ef Θ s a * ef Θ s a)) s := fun a =>
    ((hasDerivAt_ef_sq Θ a s).const_mul (u a : ℂ)).congr_deriv
      (by rw [Complex.ofReal_mul (u a), mul_assoc])
  exact hasDerivAt_sandwich A (v := fun t a => (u a : ℂ) * (ef Θ t a * ef Θ t a))
    (v' := fun a => ((u a * (2 * Θ a) : ℝ) : ℂ) * (ef Θ s a * ef Θ s a)) h i j

/-- The derivative of `k` is the sum of products of differences. -/
theorem hasDerivAt_meanField {A : Matrix m c ℂ} (hA : (A * Aᴴ).PosDef) (Θ w : c → ℝ) (s : ℝ) :
    HasDerivAt (meanField A Θ w)
      (∑ a, ∑ b, ‖proj A Θ s a b‖ ^ 2 * ((w a - w b) * (Θ a - Θ b))) s := by
  have hdet : ∀ t, (gram A Θ t).det ≠ 0 := fun t => (gram_isUnit_det hA Θ t).ne_zero
  have hc : Continuous (gram A Θ) :=
    continuous_matrix fun i j => continuous_iff_continuousAt.2 fun t =>
      (hasDerivAt_gram A Θ t i j).continuousAt
  have h := hasDerivAt_trace_inv (G := gram A Θ) (B := wgram A Θ w)
    (G' := wgram A Θ (fun a => 2 * Θ a) s) (B' := wgram A Θ (fun a => w a * (2 * Θ a)) s)
    (hasDerivAt_gram A Θ s) (hasDerivAt_wgram A Θ w s) hc hdet
  have hfun : meanField A Θ w = fun t => ((gram A Θ t)⁻¹ * wgram A Θ w t).trace.re :=
    funext fun t => (re_trace_wgram A Θ w t).symm
  rw [hfun]
  refine h.congr_deriv ?_
  have key : ((gram A Θ s)⁻¹ * wgram A Θ (fun a => w a * (2 * Θ a)) s
        - (gram A Θ s)⁻¹ * wgram A Θ (fun a => 2 * Θ a) s
          * ((gram A Θ s)⁻¹ * wgram A Θ w s)).trace
      = ((∑ a, w a * (2 * Θ a) * ∑ b, ‖proj A Θ s a b‖ ^ 2
          - ∑ a, ∑ b, 2 * Θ a * w b * ‖proj A Θ s a b‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.trace_sub, trace_wgram, trace_wgram_two, Complex.ofReal_sub, Complex.ofReal_sum,
      Complex.ofReal_sum]
    refine congrArg₂ (fun x y : ℂ => x - y) ?_ ?_
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [proj_diag hA Θ s a]
      exact (Complex.ofReal_mul _ _).symm
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [proj_prod hA Θ s a b, Complex.ofReal_mul (2 * Θ a * w b), Complex.ofReal_mul (2 * Θ a)]
  rw [key, Complex.ofReal_re]
  exact sum_identity (fun a b => ‖proj A Θ s a b‖ ^ 2) (proj_norm_symm hA Θ s) w Θ

/-- `(ln det (A e^{2Θ(x)} Aᴴ))' = 2 ∑_a Θ_a' K_aa`. -/
theorem hasDerivAt_log_det_gram {A : Matrix m c ℂ} (hA : (A * Aᴴ).PosDef) {Θ : ℝ → c → ℝ} {Θ' : c → ℝ} {d : ℝ}
    (hΘ : ∀ a, HasDerivAt (fun x => Θ x a) (Θ' a) d) (s : ℝ) :
    HasDerivAt (fun x => Real.log ‖(gram A (Θ x) s).det‖) (2 * s * meanField A (Θ d) Θ' s) d := by
  have h1 : ∀ a, HasDerivAt (fun x => ((Real.exp (2 * s * Θ x a) : ℝ) : ℂ))
      (((2 * s * Θ' a : ℝ) : ℂ) * (ef (Θ d) s a * ef (Θ d) s a)) d := by
    intro a
    have h2 : HasDerivAt (fun x => 2 * s * Θ x a) (2 * s * Θ' a) d := (hΘ a).const_mul (2 * s)
    refine h2.exp.ofReal_comp.congr_deriv ?_
    rw [ef_sq, Complex.ofReal_mul (Real.exp _)]
    exact mul_comm _ _
  have hM : ∀ i j, HasDerivAt (fun x => gram A (Θ x) s i j)
      (wgram A (Θ d) (fun a => 2 * s * Θ' a) s i j) d := fun i j =>
    hasDerivAt_sandwich A (v := fun x a => ((Real.exp (2 * s * Θ x a) : ℝ) : ℂ))
      (v' := fun a => ((2 * s * Θ' a : ℝ) : ℂ) * (ef (Θ d) s a * ef (Θ d) s a)) h1 i j
  have h := hasDerivAt_log_norm_det (M := fun x => gram A (Θ x) s)
    (M' := wgram A (Θ d) (fun a => 2 * s * Θ' a) s) (d := d) hM
    (gram_isUnit_det hA (Θ d) s).ne_zero
  refine h.congr_deriv ?_
  have h3 := re_trace_wgram A (Θ d) (fun a => 2 * s * Θ' a) s
  refine h3.trans ?_
  unfold meanField
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact mul_assoc _ _ _

end Weights

end CasimirCeiling
