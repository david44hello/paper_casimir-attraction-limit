-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CasimirCeiling.Defs.Main

/-!
# More response, less energy

Section 4: inversion reverses the order of the operators `M₀ + μ₀ K`, so the logarithm in the scattering formula falls
when the response of one body is raised and that of the other is positive.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped InnerProductSpace Matrix

namespace CasimirCeiling

section Abstract
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {V : Submodule ℂ H}

private lemma norm_lower_bound {M : V →ₗ[ℂ] H} {b : ℝ} (hb : 0 < b)
    (hM : ∀ u : V, b * ‖(u : H)‖ ^ 2 ≤ (⟪(u : H), M u⟫_ℂ).re) (u : V) :
    b * ‖(u : H)‖ ≤ ‖M u‖ := by
  by_cases hu : ‖(u : H)‖ = 0
  · rw [hu, mul_zero]
    exact norm_nonneg _
  · have hupos : 0 < ‖(u : H)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu)
    have h1 : b * ‖(u : H)‖ ^ 2 ≤ ‖(u : H)‖ * ‖M u‖ :=
      le_trans (hM u) (le_trans (Complex.re_le_norm _) (norm_inner_le_norm _ _))
    have h2 : (b * ‖(u : H)‖) * ‖(u : H)‖ ≤ ‖M u‖ * ‖(u : H)‖ := by linarith
    exact le_of_mul_le_mul_right h2 hupos

private lemma injective_of_lower_bound {M : V →ₗ[ℂ] H} {b : ℝ} (hb : 0 < b)
    (hM : ∀ u : V, b * ‖(u : H)‖ ^ 2 ≤ (⟪(u : H), M u⟫_ℂ).re) : Function.Injective M := by
  intro u₁ u₂ h
  have h0 : M (u₁ - u₂) = 0 := by rw [map_sub, h, sub_self]
  have hle : b * ‖((u₁ - u₂ : V) : H)‖ ≤ 0 := by
    simpa [h0] using norm_lower_bound hb hM (u₁ - u₂)
  have hnorm : ‖((u₁ - u₂ : V) : H)‖ = 0 := by nlinarith [norm_nonneg ((u₁ - u₂ : V) : H)]
  exact sub_eq_zero.1 (Subtype.ext (norm_eq_zero.1 hnorm))

private lemma surjective_add_step {M : V →ₗ[ℂ] H} {b : ℝ} (hb : 0 < b)
    (hM : ∀ u : V, b * ‖(u : H)‖ ^ 2 ≤ (⟪(u : H), M u⟫_ℂ).re) (hs : Function.Surjective M)
    {C : H →L[ℂ] H} (hC : ‖C‖ ≤ b / 2) (f : H) : ∃ u : V, M u + C u = f := by
  let e : V ≃ₗ[ℂ] H := LinearEquiv.ofBijective M ⟨injective_of_lower_bound hb hM, hs⟩
  let φ : H → H := fun g => f - C (e.symm g : H)
  let K : NNReal := ⟨1 / 2, by norm_num⟩
  have hK : K < 1 := by change (1 / 2 : ℝ) < 1; norm_num
  have hlip : LipschitzWith K φ := by
    refine lipschitzWith_iff_dist_le_mul.2 fun g₁ g₂ => ?_
    have hdiff : φ g₁ - φ g₂ = C ((e.symm (g₂ - g₁) : V) : H) := by
      simp only [φ, map_sub, Submodule.coe_sub]
      abel
    rw [dist_eq_norm, dist_eq_norm, hdiff]
    have h1 : ‖C ((e.symm (g₂ - g₁) : V) : H)‖ ≤ ‖C‖ * ‖((e.symm (g₂ - g₁) : V) : H)‖ :=
      C.le_opNorm _
    have hMe : M (e.symm (g₂ - g₁)) = g₂ - g₁ := e.apply_symm_apply (g₂ - g₁)
    have h2 : b * ‖((e.symm (g₂ - g₁) : V) : H)‖ ≤ ‖g₂ - g₁‖ := by
      have h := norm_lower_bound hb hM (e.symm (g₂ - g₁))
      rwa [hMe] at h
    have h3 : ‖((e.symm (g₂ - g₁) : V) : H)‖ ≤ ‖g₂ - g₁‖ / b := (le_div_iff₀' hb).2 h2
    have h4 : ‖C‖ * ‖((e.symm (g₂ - g₁) : V) : H)‖ ≤ (b / 2) * (‖g₂ - g₁‖ / b) :=
      mul_le_mul hC h3 (norm_nonneg _) (by linarith)
    have h5 : (b / 2) * (‖g₂ - g₁‖ / b) = (K : ℝ) * ‖g₁ - g₂‖ := by
      rw [norm_sub_rev]
      change (b / 2) * (‖g₁ - g₂‖ / b) = (1 / 2 : ℝ) * ‖g₁ - g₂‖
      field_simp [hb.ne']
    exact le_trans h1 (le_trans h4 h5.le)
  have hφ : ContractingWith K φ := ⟨hK, hlip⟩
  let g := hφ.fixedPoint φ
  have hg : φ g = g := hφ.fixedPoint_isFixedPt
  refine ⟨e.symm g, ?_⟩
  have hMg : M (e.symm g) = g := e.apply_symm_apply g
  have hg' : f - C (e.symm g : H) = g := hg
  rw [hMg]
  exact (sub_eq_iff_eq_add.1 hg').symm

/-- If `M ≥ b > 0` maps its domain onto `H` and `B ≥ 0` is bounded, then `M + B` maps the domain onto `H`. -/
theorem surjective_add {M : V →ₗ[ℂ] H} {b : ℝ} (hb : 0 < b)
    (hM : ∀ u : V, b * ‖(u : H)‖ ^ 2 ≤ (⟪(u : H), M u⟫_ℂ).re) (hs : Function.Surjective M) {B : H →L[ℂ] H}
    (hB : 0 ≤ B) (f : H) : ∃ u : V, M u + B u = f := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖B‖ / b)
  have hNpos : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  let Mt : ℝ → V →ₗ[ℂ] H := fun t => M + (t : ℂ) • (B.toLinearMap.comp V.subtype)
  have hMt_low : ∀ t : ℝ, 0 ≤ t → ∀ u : V, b * ‖(u : H)‖ ^ 2 ≤ (⟪(u : H), Mt t u⟫_ℂ).re := by
    intro t ht u
    have hBu : 0 ≤ (⟪(u : H), B (u : H)⟫_ℂ).re := by
      simpa using (ContinuousLinearMap.nonneg_iff_isPositive.1 hB).re_inner_nonneg_right (u : H)
    have hre : (⟪(u : H), Mt t u⟫_ℂ).re = (⟪(u : H), M u⟫_ℂ).re + t * (⟪(u : H), B (u : H)⟫_ℂ).re := by
      simp [Mt, inner_add_right, inner_smul_right, Complex.re_ofReal_mul]
    rw [hre]
    nlinarith [hM u]
  have hstep_norm : ‖((1 / (N : ℝ) : ℝ) : ℂ) • B‖ ≤ b / 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h1 : 2 * ‖B‖ < b * (N : ℝ) :=
      lt_of_lt_of_eq ((div_lt_iff₀ hb).1 hN) (mul_comm (N : ℝ) b)
    rw [show (1 / (N : ℝ)) * ‖B‖ = ‖B‖ / (N : ℝ) by ring, div_le_iff₀ hNpos,
      show b / 2 * (N : ℝ) = (b * (N : ℝ)) / 2 by ring]
    linarith
  have hind : ∀ k : ℕ, Function.Surjective (Mt ((k : ℝ) / (N : ℝ))) := by
    intro k
    induction k with
    | zero =>
      intro g
      obtain ⟨u, hu⟩ := hs g
      exact ⟨u, by simpa [Mt] using hu⟩
    | succ k ih =>
      intro g
      have hlow_k := hMt_low ((k : ℝ) / (N : ℝ)) (by positivity)
      obtain ⟨u, hu⟩ := surjective_add_step hb hlow_k ih hstep_norm g
      refine ⟨u, ?_⟩
      have hcast : (((k + 1 : ℕ) : ℝ) / (N : ℝ)) = (k : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by
        push_cast; ring
      have heq : Mt (((k + 1 : ℕ) : ℝ) / (N : ℝ)) u =
          Mt ((k : ℝ) / (N : ℝ)) u + (((1 / (N : ℝ) : ℝ) : ℂ) • B) (u : H) := by
        rw [hcast]
        simp only [Mt, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
          ContinuousLinearMap.coe_coe, Submodule.coe_subtype, ContinuousLinearMap.smul_apply,
          Complex.ofReal_add, add_smul, add_assoc]
      rw [heq, hu]
  obtain ⟨u, hu⟩ := hind N f
  refine ⟨u, ?_⟩
  simpa [Mt, div_self hNne] using hu

/-- Inversion reverses the order: for a symmetric `M ≥ 0`, if `M u₁ = f` and `(M + B) u₂ = f` with `B ≥ 0`, then
`⟨f, u₂⟩ ≤ ⟨f, u₁⟩`. -/
theorem inner_inverse_le {M : V →ₗ[ℂ] H} (hsym : ∀ u v : V, ⟪M u, (v : H)⟫_ℂ = ⟪(u : H), M v⟫_ℂ)
    (hM : ∀ u : V, 0 ≤ (⟪(u : H), M u⟫_ℂ).re) {B : H →L[ℂ] H} (hB : 0 ≤ B) {f : H} {u₁ u₂ : V}
    (h₁ : M u₁ = f) (h₂ : M u₂ + B u₂ = f) : (⟪f, (u₂ : H)⟫_ℂ).re ≤ (⟪f, (u₁ : H)⟫_ℂ).re := by
  have hre_symm : ∀ x y : H, (⟪x, y⟫_ℂ).re = (⟪y, x⟫_ℂ).re := fun x y => by
    rw [← inner_conj_symm, Complex.conj_re]
  have hdiff : 0 ≤ (⟪((u₁ - u₂ : V) : H), M (u₁ - u₂)⟫_ℂ).re := hM (u₁ - u₂)
  have hexp : (⟪((u₁ - u₂ : V) : H), M (u₁ - u₂)⟫_ℂ).re =
      (⟪(u₁ : H), M u₁⟫_ℂ).re - (⟪(u₁ : H), M u₂⟫_ℂ).re -
        (⟪(u₂ : H), M u₁⟫_ℂ).re + (⟪(u₂ : H), M u₂⟫_ℂ).re := by
    simp only [Submodule.coe_sub, map_sub, inner_sub_left, inner_sub_right, Complex.sub_re]
    ring
  have h11 : (⟪(u₁ : H), M u₁⟫_ℂ).re = (⟪f, (u₁ : H)⟫_ℂ).re := by
    rw [hre_symm, h₁]
  have h12 : (⟪(u₁ : H), M u₂⟫_ℂ).re = (⟪f, (u₂ : H)⟫_ℂ).re := by
    rw [← hsym u₁ u₂, h₁]
  have h21 : (⟪(u₂ : H), M u₁⟫_ℂ).re = (⟪f, (u₂ : H)⟫_ℂ).re := by
    rw [hre_symm, h₁]
  have hB2 : 0 ≤ (⟪(u₂ : H), B (u₂ : H)⟫_ℂ).re := by
    simpa using (ContinuousLinearMap.nonneg_iff_isPositive.1 hB).re_inner_nonneg_right (u₂ : H)
  have hf2 : (⟪f, (u₂ : H)⟫_ℂ).re = (⟪(u₂ : H), M u₂⟫_ℂ).re + (⟪(u₂ : H), B (u₂ : H)⟫_ℂ).re := by
    rw [hre_symm, ← h₂, inner_add_right, Complex.add_re]
  linarith

private lemma isPositive_of_symm_re_nonneg {T : H →L[ℂ] H}
    (hsym : ∀ x y : H, ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ)
    (hre : ∀ x : H, 0 ≤ (⟪x, T x⟫_ℂ).re) : T.IsPositive :=
  ⟨hsym, fun x => by
    change 0 ≤ RCLike.re ⟪T x, x⟫_ℂ
    rw [hsym x x]
    simpa using hre x⟩

private lemma ofReal_smul_nonneg {r : ℝ} (hr : 0 ≤ r) {T : H →L[ℂ] H} (hT : 0 ≤ T) :
    0 ≤ (r : ℂ) • T := by
  have hTp : T.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.1 hT
  have hTsym : ∀ x y : H, ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hTp.isSelfAdjoint
  refine ContinuousLinearMap.nonneg_iff_isPositive.2 (isPositive_of_symm_re_nonneg ?_ ?_)
  · intro x y
    simp only [ContinuousLinearMap.smul_apply, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, hTsym x y]
  · intro x
    have hre : 0 ≤ (⟪x, T x⟫_ℂ).re := by simpa using hTp.re_inner_nonneg_right x
    simpa [ContinuousLinearMap.smul_apply, inner_smul_right, Complex.re_ofReal_mul] using
      mul_nonneg hr hre

end Abstract

variable {L : Period} {cell : Set Plane} {c μ₀ ξ d : ℝ} {q : Plane} {I : Type*}

theorem exists_isInverse {M : FreeOperator L cell c} {K : Field cell →L[ℂ] Field cell}
    (h : M.Invertible μ₀ ξ q K) : ∃ G, M.IsInverse μ₀ ξ q K G := by
  obtain ⟨b, hb, hlow, hsurj⟩ := h
  let L : M.dom ξ q →ₗ[ℂ] Field cell :=
    M.op ξ q + (μ₀ : ℂ) • (K.toLinearMap.comp (M.dom ξ q).subtype)
  have hL_low : ∀ u : M.dom ξ q, b * ‖(u : Field cell)‖ ^ 2 ≤ (⟪(u : Field cell), L u⟫_ℂ).re := hlow
  have hL_surj : Function.Surjective L := hsurj
  let e : M.dom ξ q ≃ₗ[ℂ] Field cell :=
    LinearEquiv.ofBijective L ⟨injective_of_lower_bound hb hL_low, hL_surj⟩
  let Glin : Field cell →ₗ[ℂ] Field cell := (M.dom ξ q).subtype.comp e.symm.toLinearMap
  have hGlin_bound : ∀ f : Field cell, ‖Glin f‖ ≤ b⁻¹ * ‖f‖ := by
    intro f
    have hLe : L (e.symm f) = f := e.apply_symm_apply f
    have hbnd : b * ‖(e.symm f : Field cell)‖ ≤ ‖f‖ := by
      simpa [hLe] using norm_lower_bound hb hL_low (e.symm f)
    have hmul : b * ‖Glin f‖ ≤ b * (b⁻¹ * ‖f‖) := by
      rw [← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul]
      exact hbnd
    exact le_of_mul_le_mul_left hmul hb
  let G : Field cell →L[ℂ] Field cell := Glin.mkContinuous b⁻¹ hGlin_bound
  refine ⟨G, fun f => ⟨e.symm f, ?_, ?_⟩⟩
  · simp [G, Glin]
  · exact e.apply_symm_apply f

theorem invertible_add {M : FreeOperator L cell c} (hμ : 0 < μ₀) {K δ : Field cell →L[ℂ] Field cell}
    (h : M.Invertible μ₀ ξ q K) (hδ : 0 ≤ δ) : M.Invertible μ₀ ξ q (K + δ) := by
  obtain ⟨b, hb, hlow, hsurj⟩ := h
  have hB : 0 ≤ (μ₀ : ℂ) • δ := ofReal_smul_nonneg hμ.le hδ
  let L : M.dom ξ q →ₗ[ℂ] Field cell :=
    M.op ξ q + (μ₀ : ℂ) • (K.toLinearMap.comp (M.dom ξ q).subtype)
  have hL_low : ∀ u : M.dom ξ q, b * ‖(u : Field cell)‖ ^ 2 ≤ (⟪(u : Field cell), L u⟫_ℂ).re := hlow
  have hL_surj : Function.Surjective L := hsurj
  refine ⟨b, hb, ?_, ?_⟩
  · intro u
    have hBu : 0 ≤ (⟪(u : Field cell), ((μ₀ : ℂ) • δ) (u : Field cell)⟫_ℂ).re := by
      simpa using (ContinuousLinearMap.nonneg_iff_isPositive.1 hB).re_inner_nonneg_right (u : Field cell)
    have heq : M.op ξ q u + (μ₀ : ℂ) • (K + δ) u =
        (M.op ξ q u + (μ₀ : ℂ) • K u) + ((μ₀ : ℂ) • δ) u := by
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_add, add_assoc]
    rw [heq, inner_add_right, Complex.add_re]
    linarith [hlow u]
  · intro f
    obtain ⟨u, hu⟩ := surjective_add (M := L) hb hL_low hL_surj hB f
    refine ⟨u, ?_⟩
    have heq : M.op ξ q u + (μ₀ : ℂ) • (K + δ) u = L u + ((μ₀ : ℂ) • δ) u := by
      simp only [L, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        ContinuousLinearMap.coe_coe, Submodule.coe_subtype, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, smul_add, add_assoc]
    rw [heq, hu]

private lemma ActsIn.sub {K D : Field cell →L[ℂ] Field cell} {S : Set Space}
    (hD : ActsIn D S) (hK : ActsIn K S) : ActsIn (D - K) S := by
  refine ⟨fun u hu => ?_, fun u => ?_⟩
  · simp [hD.1 u hu, hK.1 u hu]
  · filter_upwards [hD.2 u, hK.2 u, Lp.coeFn_sub (D u) (K u)] with x hDx hKx hsub hx
    change (D u - K u) x = 0
    rw [hsub, Pi.sub_apply, hDx hx, hKx hx, sub_self]

private lemma antitone_along_segment {M : FreeOperator L cell c} (hμ : 0 < μ₀)
    {b : HilbertBasis I ℂ (Field cell)} {K K' δ : Field cell →L[ℂ] Field cell}
    (hK : IsSelfAdjoint K) (hK' : 0 ≤ K') (hδ : 0 ≤ δ) (h : M.Invertible μ₀ ξ q K)
    {φ : ℝ → ℝ}
    (hφ : ∀ s ∈ Icc (0 : ℝ) 1, M.Invertible μ₀ ξ q (K + (s : ℂ) • δ) → M.Invertible μ₀ ξ q (K + (s : ℂ) • δ + K') →
      ∀ G G₁₂ : Field cell →L[ℂ] Field cell, M.IsInverse μ₀ ξ q (K + (s : ℂ) • δ) G → M.IsInverse μ₀ ξ q (K + (s : ℂ) • δ + K') G₁₂ →
      HasDerivWithinAt φ (μ₀ * traceWith b (G₁₂ - G) δ) (Icc 0 1) s) :
    φ 1 ≤ φ 0 := by
  have hstep : ∀ s ∈ Icc (0 : ℝ) 1, ∃ dφ ≤ (0 : ℝ), HasDerivWithinAt φ dφ (Icc 0 1) s := by
    intro s hs
    have hsδ : 0 ≤ (s : ℂ) • δ := ofReal_smul_nonneg hs.1 hδ
    have hinv1 : M.Invertible μ₀ ξ q (K + (s : ℂ) • δ) := invertible_add hμ h hsδ
    have hinv2 : M.Invertible μ₀ ξ q (K + (s : ℂ) • δ + K') := invertible_add hμ hinv1 hK'
    obtain ⟨G, hG⟩ := exists_isInverse hinv1
    obtain ⟨G₁₂, hG₁₂⟩ := exists_isInverse hinv2
    refine ⟨μ₀ * traceWith b (G₁₂ - G) δ, ?_, hφ s hs hinv1 hinv2 G G₁₂ hG hG₁₂⟩
    let Ms : M.dom ξ q →ₗ[ℂ] Field cell :=
      M.op ξ q + (μ₀ : ℂ) • ((K + (s : ℂ) • δ).toLinearMap.comp (M.dom ξ q).subtype)
    have hMs_sym : ∀ u v : M.dom ξ q, ⟪Ms u, (v : Field cell)⟫_ℂ = ⟪(u : Field cell), Ms v⟫_ℂ := by
      intro u v
      have hK_sym : ∀ x y, ⟪K x, y⟫_ℂ = ⟪x, K y⟫_ℂ :=
        ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hK
      have hδ_sym : ∀ x y, ⟪δ x, y⟫_ℂ = ⟪x, δ y⟫_ℂ :=
        ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1
          (ContinuousLinearMap.nonneg_iff_isPositive.1 hδ).isSelfAdjoint
      simp only [Ms, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        ContinuousLinearMap.coe_coe, Submodule.coe_subtype, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, Complex.conj_ofReal]
      rw [M.symmetric ξ q u v, hK_sym u v, hδ_sym u v]
    have hMs_nonneg : ∀ u : M.dom ξ q, 0 ≤ (⟪(u : Field cell), Ms u⟫_ℂ).re := by
      intro u
      obtain ⟨b₁, hb₁, hlow₁, _⟩ := hinv1
      exact le_trans (mul_nonneg hb₁.le (sq_nonneg _)) (hlow₁ u)
    have hB' : 0 ≤ (μ₀ : ℂ) • K' := ofReal_smul_nonneg hμ.le hK'
    have hterm : ∀ f : Field cell, (⟪f, (G₁₂ - G) f⟫_ℂ).re ≤ 0 := by
      intro f
      obtain ⟨u₁, hu₁_eq, hu₁_op⟩ := hG f
      obtain ⟨u₂, hu₂_eq, hu₂_op⟩ := hG₁₂ f
      have h₁ : Ms u₁ = f := hu₁_op
      have h₂ : Ms u₂ + ((μ₀ : ℂ) • K') u₂ = f := by
        have heq : Ms u₂ + ((μ₀ : ℂ) • K') u₂ = M.op ξ q u₂ + (μ₀ : ℂ) • (K + (s : ℂ) • δ + K') u₂ := by
          simp only [Ms, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
            ContinuousLinearMap.coe_coe, Submodule.coe_subtype, ContinuousLinearMap.add_apply,
            ContinuousLinearMap.smul_apply, smul_add, add_assoc]
        rw [heq, hu₂_op]
      have hle := inner_inverse_le hMs_sym hMs_nonneg hB' h₁ h₂
      rw [hu₁_eq, hu₂_eq] at hle
      have hsub : (⟪f, (G₁₂ - G) f⟫_ℂ).re = (⟪f, G₁₂ f⟫_ℂ).re - (⟪f, G f⟫_ℂ).re := by
        simp only [ContinuousLinearMap.sub_apply, inner_sub_right, Complex.sub_re]
      linarith
    refine mul_nonpos_of_nonneg_of_nonpos hμ.le ?_
    exact tsum_nonpos fun i => hterm _
  have hcont : ContinuousOn φ (Icc 0 1) := fun s hs => by
    obtain ⟨_, _, hd⟩ := hstep s hs
    exact hd.continuousWithinAt
  have hdiff : DifferentiableOn ℝ φ (interior (Icc 0 1)) := fun s hs => by
    obtain ⟨_, _, hd⟩ := hstep s (interior_subset hs)
    exact (hd.hasDerivAt (mem_interior_iff_mem_nhds.1 hs)).differentiableAt.differentiableWithinAt
  have hderiv_nonpos : ∀ s ∈ interior (Icc (0 : ℝ) 1), deriv φ s ≤ 0 := fun s hs => by
    obtain ⟨dφ, hdφ, hd⟩ := hstep s (interior_subset hs)
    rw [(hd.hasDerivAt (mem_interior_iff_mem_nhds.1 hs)).deriv]
    exact hdφ
  have hant : AntitoneOn φ (Icc 0 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hcont hdiff hderiv_nonpos
  exact hant (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one

/-- Step 2 of Theorem 4.1 for body 1: raising its response lowers the logarithm, if the response of body 2 is positive. -/
theorem response_antitone_below (hd : 0 < d) {M : FreeOperator L cell c} (hμ : 0 < μ₀) {b : HilbertBasis I ℂ (Field cell)}
    {Λ : (Field cell →L[ℂ] Field cell) → (Field cell →L[ℂ] Field cell) → ℝ} (hΛ : ChangeFormula M μ₀ ξ q d b Λ)
    {K K' D : Field cell →L[ℂ] Field cell} (hK : IsSelfAdjoint K) (hK' : 0 ≤ K') (hD : K ≤ D)
    (h : M.Invertible μ₀ ξ q K) (h' : M.Invertible μ₀ ξ q K') (hKs : ActsIn K below) (hDs : ActsIn D below) (hKs' : ActsIn K' (above d)) :
    Λ D K' ≤ Λ K K' := by
  have hδ : 0 ≤ D - K := ContinuousLinearMap.nonneg_iff_isPositive.2 (ContinuousLinearMap.le_def.1 hD)
  have hK'sa : IsSelfAdjoint K' := (ContinuousLinearMap.nonneg_iff_isPositive.1 hK').isSelfAdjoint
  have hδs : ActsIn (D - K) below := hDs.sub hKs
  have hle := antitone_along_segment hμ hK hK' hδ h
    (φ := fun r : ℝ => Λ (K + (r : ℂ) • (D - K)) K')
    (fun s hs hi hi₁₂ G G₁₂ hG hG₁₂ => ((hΛ hd K K' (D - K) G G₁₂ hK hK'sa hδ s hs hi h' hi₁₂ hG hG₁₂).1 hKs hδs hKs').2)
  have h0 : K + ((0 : ℝ) : ℂ) • (D - K) = K := ContinuousLinearMap.ext fun x => by simp
  have h1 : K + ((1 : ℝ) : ℂ) • (D - K) = D := ContinuousLinearMap.ext fun x => by simp
  simpa only [h0, h1] using hle

/-- Step 2 of Theorem 4.1 for body 2. -/
theorem response_antitone_above (hd : 0 < d) {M : FreeOperator L cell c} (hμ : 0 < μ₀) {b : HilbertBasis I ℂ (Field cell)}
    {Λ : (Field cell →L[ℂ] Field cell) → (Field cell →L[ℂ] Field cell) → ℝ} (hΛ : ChangeFormula M μ₀ ξ q d b Λ)
    {K K' D : Field cell →L[ℂ] Field cell} (hK : IsSelfAdjoint K) (hK' : 0 ≤ K') (hD : K ≤ D)
    (h : M.Invertible μ₀ ξ q K) (h' : M.Invertible μ₀ ξ q K') (hKs : ActsIn K (above d)) (hDs : ActsIn D (above d)) (hKs' : ActsIn K' below) :
    Λ K' D ≤ Λ K' K := by
  have hδ : 0 ≤ D - K := ContinuousLinearMap.nonneg_iff_isPositive.2 (ContinuousLinearMap.le_def.1 hD)
  have hK'sa : IsSelfAdjoint K' := (ContinuousLinearMap.nonneg_iff_isPositive.1 hK').isSelfAdjoint
  have hδs : ActsIn (D - K) (above d) := hDs.sub hKs
  have hle := antitone_along_segment hμ hK hK' hδ h
    (φ := fun r : ℝ => Λ K' (K + (r : ℂ) • (D - K)))
    (fun s hs hi hi₁₂ G G₁₂ hG hG₁₂ => ((hΛ hd K K' (D - K) G G₁₂ hK hK'sa hδ s hs hi h' hi₁₂ hG hG₁₂).2 hKs hδs hKs').2)
  have h0 : K + ((0 : ℝ) : ℂ) • (D - K) = K := ContinuousLinearMap.ext fun x => by simp
  have h1 : K + ((1 : ℝ) : ℂ) • (D - K) = D := ContinuousLinearMap.ext fun x => by simp
  simpa only [h0, h1] using hle

/-- The multiplication by a tensor field that vanishes outside `S` acts only in `S`. -/
theorem IsMultiplication.actsIn {A : Field cell →L[ℂ] Field cell} {χ : Space → Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsMultiplication A χ) {S : Set Space} (h : ∀ x, x ∉ S → χ x = 0) : ActsIn A S := by
  have h0 : (0 : Matrix (Fin 3) (Fin 3) ℝ).map Complex.ofReal = 0 := by ext i j; simp
  refine ⟨fun u hu => ?_, fun u => ?_⟩
  · apply Lp.ext
    filter_upwards [hA u, hu,
      Lp.coeFn_zero (EuclideanSpace ℂ (Fin 3)) 2 ((volume.restrict cell).prod (volume : Measure ℝ))] with
      x hAx hux h0x
    rw [hAx, h0x, Pi.zero_apply]
    by_cases hx : x ∈ S
    · rw [hux hx, map_zero]
    · rw [h x hx, h0, map_zero, LinearMap.zero_apply]
  · filter_upwards [hA u] with x hAx hx
    rw [hAx, h x hx, h0, map_zero, LinearMap.zero_apply]

private lemma toEuclideanLin_map_apply (M : Matrix (Fin 3) (Fin 3) ℝ)
    (v : EuclideanSpace ℂ (Fin 3)) (i : Fin 3) :
    Matrix.toEuclideanLin (M.map Complex.ofReal) v i = ∑ j : Fin 3, (M i j : ℂ) * v j := by
  change (M.map Complex.ofReal *ᵥ v.ofLp) i = _
  simp [Matrix.mulVec, dotProduct, Matrix.map_apply]

private lemma inner_toEuclideanLin_symm {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsHermitian)
    (v w : EuclideanSpace ℂ (Fin 3)) :
    ⟪Matrix.toEuclideanLin (M.map Complex.ofReal) v, w⟫_ℂ =
      ⟪v, Matrix.toEuclideanLin (M.map Complex.ofReal) w⟫_ℂ := by
  have hsym : ∀ i j : Fin 3, M j i = M i j := fun i j => by
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hM i) j
  simp only [PiLp.inner_apply, toEuclideanLin_map_apply, sum_inner, inner_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal, hsym i j]
  ring

private lemma re_inner_toEuclideanLin_nonneg {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.PosSemidef)
    (v : EuclideanSpace ℂ (Fin 3)) :
    0 ≤ (⟪v, Matrix.toEuclideanLin (M.map Complex.ofReal) v⟫_ℂ).re := by
  have h1 := hM.dotProduct_mulVec_nonneg fun i => (v i).re
  have h2 := hM.dotProduct_mulVec_nonneg fun i => (v i).im
  have e : (⟪v, Matrix.toEuclideanLin (M.map Complex.ofReal) v⟫_ℂ).re =
      (star fun i => (v i).re) ⬝ᵥ (M *ᵥ fun i => (v i).re) + (star fun i => (v i).im) ⬝ᵥ (M *ᵥ fun i => (v i).im) := by
    simp only [PiLp.inner_apply, toEuclideanLin_map_apply, RCLike.inner_apply, Complex.re_sum, dotProduct,
      Matrix.mulVec, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [Complex.mul_re, Complex.mul_im]
    ring
  rw [e]
  exact add_nonneg h1 h2

/-- A larger tensor field gives a larger multiplication operator. -/
theorem multiplication_mono {A A' : Field cell →L[ℂ] Field cell} {χ χ' : Space → Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsMultiplication A χ) (hA' : IsMultiplication A' χ')
    (h : ∀ᵐ x ∂(volume.restrict cell).prod (volume : Measure ℝ), (χ' x - χ x).PosSemidef) : A ≤ A' := by
  let μ := (volume.restrict cell).prod (volume : Measure ℝ)
  have hdiff : ∀ u : Field cell, ∀ᵐ x ∂μ,
      ((A' - A) u) x = Matrix.toEuclideanLin ((χ' x - χ x).map Complex.ofReal) (u x) := by
    intro u
    filter_upwards [hA' u, hA u, Lp.coeFn_sub (A' u) (A u)] with x hA'x hAx hsub
    have hmap : (χ' x - χ x).map Complex.ofReal =
        (χ' x).map Complex.ofReal - (χ x).map Complex.ofReal := by
      ext i j; simp
    change (A' u - A u) x = _
    rw [hsub, Pi.sub_apply, hA'x, hAx, hmap, map_sub, LinearMap.sub_apply]
  refine ContinuousLinearMap.le_def.2 (isPositive_of_symm_re_nonneg ?_ ?_)
  · intro u v
    rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hdiff u, hdiff v, h] with x hdu hdv hpos
    rw [hdu, hdv]
    exact inner_toEuclideanLin_symm hpos.1 (u x) (v x)
  · intro u
    rw [MeasureTheory.L2.inner_def]
    have hint : Integrable (fun a => ⟪u a, ((A' - A) u) a⟫_ℂ) μ :=
      MeasureTheory.L2.integrable_inner u ((A' - A) u)
    have hre : (∫ a, ⟪u a, ((A' - A) u) a⟫_ℂ ∂μ).re =
        ∫ a, (⟪u a, ((A' - A) u) a⟫_ℂ).re ∂μ := by
      simpa using (integral_re hint).symm
    rw [hre]
    refine MeasureTheory.integral_nonneg_of_ae ?_
    filter_upwards [hdiff u, h] with x hdx hpos
    rw [hdx]
    exact re_inner_toEuclideanLin_nonneg hpos (u x)

/-- The order of the logarithms passes to the energy. -/
theorem responseEnergy_mono (C : Constants) (L : Period)
    {Λ : ℝ → Plane → (Field cell →L[ℂ] Field cell) → (Field cell →L[ℂ] Field cell) → ℝ}
    {K₁ K₂ D₁ D₂ : ℝ → Plane → Field cell →L[ℂ] Field cell} {T : ℝ} (hT : 0 ≤ T)
    (hK : ResponseConverges C L Λ K₁ K₂ T) (hD : ResponseConverges C L Λ D₁ D₂ T)
    (h : ∀ ξ, 0 < ξ → ∀ q, Λ ξ q (D₁ ξ q) (D₂ ξ q) ≤ Λ ξ q (K₁ ξ q) (K₂ ξ q)) :
    responseEnergy C L Λ D₁ D₂ T ≤ responseEnergy C L Λ K₁ K₂ T := by
  have hmean : ∀ ξ, 0 < ξ → responseMean L Λ D₁ D₂ ξ ≤ responseMean L Λ K₁ K₂ ξ := by
    intro ξ hξ
    unfold responseMean Period.mean
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact setIntegral_mono (hD.1 ξ hξ) (hK.1 ξ hξ) (h ξ hξ)
  unfold responseEnergy Constants.thermalSum
  by_cases hT0 : T = 0
  · rw [if_pos hT0, if_pos hT0]
    have hcoeff : 0 ≤ C.hbar / (2 * Real.pi) :=
      div_nonneg C.hbar_pos.le (by positivity)
    refine mul_le_mul_of_nonneg_left ?_ hcoeff
    exact setIntegral_mono_on (hD.2.1 hT0) (hK.2.1 hT0) measurableSet_Ioi fun ξ hξ => hmean ξ hξ
  · rw [if_neg hT0, if_neg hT0]
    have hTpos : 0 < T := lt_of_le_of_ne hT (Ne.symm hT0)
    obtain ⟨hKsum, ℓK, hℓK⟩ := hK.2.2 hTpos
    obtain ⟨hDsum, ℓD, hℓD⟩ := hD.2.2 hTpos
    have hlim : limUnder (𝓝[>] (0 : ℝ)) (responseMean L Λ D₁ D₂) ≤
        limUnder (𝓝[>] (0 : ℝ)) (responseMean L Λ K₁ K₂) := by
      rw [hℓD.limUnder_eq, hℓK.limUnder_eq]
      exact le_of_tendsto_of_tendsto hℓD hℓK (eventually_mem_nhdsWithin.mono fun ξ hξ => hmean ξ hξ)
    have hfreq : ∀ n : ℕ, 0 < C.freq T (n + 1) := by
      intro n
      unfold Constants.freq
      have hpi : 0 < Real.pi := Real.pi_pos
      have hkB : 0 < C.kB := C.kB_pos
      have hhbar : 0 < C.hbar := C.hbar_pos
      have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      positivity
    have htsum : ∑' n : ℕ, responseMean L Λ D₁ D₂ (C.freq T (n + 1)) ≤
        ∑' n : ℕ, responseMean L Λ K₁ K₂ (C.freq T (n + 1)) :=
      Summable.tsum_le_tsum (fun n => hmean _ (hfreq n)) hDsum hKsum
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg C.kB_pos.le hT)
    linarith

end CasimirCeiling
