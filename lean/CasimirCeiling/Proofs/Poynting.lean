-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CasimirCeiling.Defs.Main
public import CasimirCeiling.Proofs.Contraction

/-!
# The energy that flows into a body

Steps 1 and 2 of the proof of Lemma 2.1: Poynting's theorem for Bloch waves below a plane.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ComplexConjugate InnerProductSpace

namespace CasimirCeiling

variable {Γ : AddSubgroup Plane} {S : Set Plane} {ξ : ℝ} {φ : Γ → ℂ} {E H D B : VectorField}

/-! ### Private helpers: integrals over a bounded cell -/

private lemma integrable_cell (hb : Bornology.IsBounded S) {f : Plane → ℂ} (hf : Continuous f) :
    Integrable f (volume.restrict S) := by
  have h : IntegrableOn f (closure S) volume :=
    hf.continuousOn.integrableOn_compact hb.isCompact_closure
  exact h.mono_set subset_closure

private lemma hasDerivAt_setIntegral (hb : Bornology.IsBounded S) {F F' : Plane → ℝ → ℂ}
    (hF : Continuous fun p : Plane × ℝ => F p.1 p.2)
    (hF' : Continuous fun p : Plane × ℝ => F' p.1 p.2)
    (hd : ∀ x s, HasDerivAt (F x) (F' x s) s) (t : ℝ) :
    HasDerivAt (fun s => ∫ x in S, F x s) (∫ x in S, F' x t) t := by
  have hK : IsCompact (closure S) := hb.isCompact_closure
  obtain ⟨C, hC⟩ := (hK.prod (isCompact_closedBall t 1)).exists_bound_of_continuousOn
    hF'.continuousOn
  haveI hfin : IsFiniteMeasure (volume.restrict S) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt hK.measure_lt_top⟩
  have hc : ∀ s, Continuous fun x => F x s := fun s =>
    hF.comp (continuous_id.prodMk continuous_const)
  have hc' : ∀ s, Continuous fun x => F' x s := fun s =>
    hF'.comp (continuous_id.prodMk continuous_const)
  have hbd : ∀ᵐ x ∂(volume.restrict S), ∀ s ∈ Metric.closedBall t 1, ‖F' x s‖ ≤ C := by
    refine ae_restrict_of_ae_restrict_of_subset subset_closure ?_
    exact (ae_restrict_mem hK.measurableSet).mono fun x hx s hs => hC (x, s) ⟨hx, hs⟩
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict S)
    (F := fun s x => F x s) (F' := fun s x => F' x s) (bound := fun _ => C)
    (s := Metric.closedBall t 1) (x₀ := t)
    (Metric.closedBall_mem_nhds t one_pos)
    (Eventually.of_forall fun s => (hc s).aestronglyMeasurable)
    (integrable_cell hb (hc t))
    (hc' t).aestronglyMeasurable
    hbd
    (integrable_const C)
    (Eventually.of_forall fun x s _ => hd x s)).2

/-- The integral of a periodic function over a cell does not change under a translation. -/
private lemma setIntegral_translate [Countable Γ] (hS : IsAddFundamentalDomain Γ S volume)
    {f : Plane → ℂ} (hp : ∀ (g : Γ) x, f (x + g) = f x) (w : Plane) :
    ∫ x in S, f (x + w) = ∫ x in S, f x := by
  haveI hinv : VAddInvariantMeasure Γ Plane (volume : Measure Plane) :=
    ⟨fun c s _ => measure_preimage_add volume (c : Plane) s⟩
  let T : Plane ≃ Plane :=
    { toFun := fun x => x + w
      invFun := fun x => x + -w
      left_inv := fun x => add_neg_cancel_right x w
      right_inv := fun x => neg_add_cancel_right x w }
  have hq : Measure.QuasiMeasurePreserving T.symm (volume : Measure Plane) volume :=
    (measurePreserving_add_right (volume : Measure Plane) (-w)).quasiMeasurePreserving
  have hT : IsAddFundamentalDomain Γ (T '' S) volume :=
    hS.image_of_equiv T hq (Equiv.refl Γ) (fun g x => by
      show ((g : Plane) + x) + w = (g : Plane) + (x + w)
      exact add_assoc _ _ _)
  have h1 : ∫ x in S, f x = ∫ x in T '' S, f x :=
    hS.setIntegral_eq hT (fun g x => by
      show f ((g : Plane) + x) = f x
      rw [add_comm]
      exact hp g x)
  have h2 : ∫ y in (fun x : Plane => x + w) '' S, f y = ∫ x in S, f (x + w) :=
    (measurePreserving_add_right (volume : Measure Plane) w).setIntegral_image_emb
      (measurableEmbedding_addRight w) f S
  exact h2.symm.trans h1.symm

/-! ### Private helpers: derivatives along lines -/

private lemma hasDerivAt_line {F : Plane × ℝ → ℂ} (hF : Differentiable ℝ F) (x v : Plane)
    (z s : ℝ) : HasDerivAt (fun s : ℝ => F (x + s • v, z)) (fderiv ℝ F (x + s • v, z) (v, 0)) s := by
  have h0 : HasDerivAt (fun s : ℝ => s • v) v s := by
    have h := (hasDerivAt_id' s).smul_const v
    rw [one_smul] at h
    exact h
  have h1 : HasDerivAt (fun s : ℝ => x + s • v) v s := h0.const_add x
  have h2 : HasDerivAt (fun s : ℝ => (x + s • v, z)) (v, (0 : ℝ)) s :=
    h1.prodMk (hasDerivAt_const s z)
  exact (hF (x + s • v, z)).hasFDerivAt.comp_hasDerivAt s h2

private lemma hasDerivAt_height {F : Plane × ℝ → ℂ} (hF : Differentiable ℝ F) (x : Plane)
    (s : ℝ) : HasDerivAt (fun s : ℝ => F (x, s)) (fderiv ℝ F (x, s) (0, 1)) s := by
  have h2 : HasDerivAt (fun s : ℝ => (x, s)) ((0 : Plane), (1 : ℝ)) s :=
    (hasDerivAt_const s x).prodMk (hasDerivAt_id' s)
  exact (hF (x, s)).hasFDerivAt.comp_hasDerivAt s h2

private lemma fderiv_slice {F : Plane × ℝ → ℂ} (hF : Differentiable ℝ F) (x v : Plane) (z : ℝ) :
    fderiv ℝ (fun y => F (y, z)) x v = fderiv ℝ F (x, z) (v, 0) := by
  have h : HasFDerivAt (fun y => F (y, z))
      ((fderiv ℝ F (x, z)).comp (ContinuousLinearMap.inl ℝ Plane ℝ)) x :=
    (hF (x, z)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x z)
  rw [h.fderiv]
  rfl

private lemma partialPlane_eq (f : VectorField) (k : Fin 3)
    (hF : Differentiable ℝ fun p : Plane × ℝ => f p.1 p.2 k) (i : Fin 2) (x : Plane) (z : ℝ) :
    partialPlane i f k x z =
      fderiv ℝ (fun p : Plane × ℝ => f p.1 p.2 k) (x, z) (EuclideanSpace.single i 1, 0) := by
  have h := (hasDerivAt_line hF x (EuclideanSpace.single i 1) z 0).deriv
  rw [zero_smul, add_zero] at h
  exact h

private lemma partialHeight_eq (f : VectorField) (k : Fin 3)
    (hF : Differentiable ℝ fun p : Plane × ℝ => f p.1 p.2 k) (x : Plane) (z : ℝ) :
    partialHeight f k x z = fderiv ℝ (fun p : Plane × ℝ => f p.1 p.2 k) (x, z) (0, 1) :=
  (hasDerivAt_height hF x z).deriv

/-- The mean of a derivative along the plane vanishes for a function with the periods of the lattice. -/
theorem setIntegral_partial_eq_zero [Countable Γ] (hS : IsAddFundamentalDomain Γ S volume)
    (hb : Bornology.IsBounded S) {f : Plane → ℂ} (hf : ContDiff ℝ 1 f) (hp : ∀ (g : Γ) x, f (x + g) = f x)
    (v : Plane) : ∫ x in S, fderiv ℝ f x v = 0 := by
  have hline : Continuous fun p : Plane × ℝ => p.1 + p.2 • v :=
    continuous_fst.add (continuous_snd.smul continuous_const)
  have hF : Continuous fun p : Plane × ℝ => f (p.1 + p.2 • v) := hf.continuous.comp hline
  have hG : Continuous fun p : Plane × ℝ => fderiv ℝ f (p.1 + p.2 • v) :=
    (hf.continuous_fderiv one_ne_zero).comp hline
  have hF' : Continuous fun p : Plane × ℝ => fderiv ℝ f (p.1 + p.2 • v) v :=
    hG.clm_apply continuous_const
  have hd : ∀ (x : Plane) (s : ℝ),
      HasDerivAt (fun s : ℝ => f (x + s • v)) (fderiv ℝ f (x + s • v) v) s := by
    intro x s
    have h0 : HasDerivAt (fun s : ℝ => s • v) v s := by
      have h := (hasDerivAt_id' s).smul_const v
      rw [one_smul] at h
      exact h
    have h1 : HasDerivAt (fun s : ℝ => x + s • v) v s := h0.const_add x
    exact (hf.differentiable one_ne_zero (x + s • v)).hasFDerivAt.comp_hasDerivAt s h1
  have h := hasDerivAt_setIntegral hb (F := fun x s => f (x + s • v))
    (F' := fun x s => fderiv ℝ f (x + s • v) v) hF hF' hd 0
  have hconst : (fun s : ℝ => ∫ x in S, f (x + s • v)) = fun _ => ∫ x in S, f x :=
    funext fun s => setIntegral_translate hS hp (s • v)
  have h' : HasDerivAt (fun _ : ℝ => ∫ x in S, f x)
      (∫ x in S, fderiv ℝ f (x + (0 : ℝ) • v) v) 0 := by
    rw [← hconst]
    exact h
  have h0 := h'.unique (hasDerivAt_const (0 : ℝ) (∫ x in S, f x))
  simpa only [zero_smul, add_zero] using h0

/-! ### Private helpers: the energy flux -/

/-- The component `E_a conj(H_b) - E_b conj(H_a)` of `E × H*`. -/
private def flux (E H : VectorField) (a b : Fin 3) (p : Plane × ℝ) : ℂ :=
  E p.1 p.2 a * conj (H p.1 p.2 b) - E p.1 p.2 b * conj (H p.1 p.2 a)

/-- The density `H* · B + E · D*`. -/
private def work (E H D B : VectorField) (p : Plane × ℝ) : ℂ :=
  dotConj (H p.1 p.2) (B p.1 p.2) + conj (dotConj (E p.1 p.2) (D p.1 p.2))

private lemma contDiff_mul_conj {f g : Plane × ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 fun q => f q * conj (g q) := by
  have h : ContDiff ℝ 1 fun q => conj (g q) := Complex.conjCLE.contDiff.comp hg
  exact hf.mul h

private lemma fderiv_mul_conj {f g : Plane × ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (p w : Plane × ℝ) :
    fderiv ℝ (fun q => f q * conj (g q)) p w =
      fderiv ℝ f p w * conj (g p) + f p * conj (fderiv ℝ g p w) := by
  have hf' : HasFDerivAt f (fderiv ℝ f p) p := (hf.differentiable one_ne_zero p).hasFDerivAt
  have hg' : HasFDerivAt g (fderiv ℝ g p) p := (hg.differentiable one_ne_zero p).hasFDerivAt
  have h1 : HasFDerivAt (fun q => conj (g q))
      (((Complex.conjCLE : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ).comp (fderiv ℝ g p)) p :=
    ((Complex.conjCLE : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ).hasFDerivAt.comp p hg'
  have h2 : HasFDerivAt (fun q => f q * conj (g q))
      (f p • (((Complex.conjCLE : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ).comp (fderiv ℝ g p)) +
        conj (g p) • fderiv ℝ f p) p := hf'.mul h1
  rw [h2.fderiv]
  have h3 : (f p • (((Complex.conjCLE : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ).comp (fderiv ℝ g p)) +
      conj (g p) • fderiv ℝ f p) w =
        f p * conj (fderiv ℝ g p w) + conj (g p) * fderiv ℝ f p w := rfl
  rw [h3]
  ring

private lemma flux_contDiff (hE : ∀ k, ContDiff ℝ 1 fun p : Plane × ℝ => E p.1 p.2 k)
    (hH : ∀ k, ContDiff ℝ 1 fun p : Plane × ℝ => H p.1 p.2 k) (a b : Fin 3) :
    ContDiff ℝ 1 (flux E H a b) :=
  (contDiff_mul_conj (hE a) (hH b)).sub (contDiff_mul_conj (hE b) (hH a))

private lemma flux_fderiv (hE : ∀ k, ContDiff ℝ 1 fun p : Plane × ℝ => E p.1 p.2 k)
    (hH : ∀ k, ContDiff ℝ 1 fun p : Plane × ℝ => H p.1 p.2 k) (a b : Fin 3) (x : Plane) (z : ℝ)
    (w : Plane × ℝ) :
    fderiv ℝ (flux E H a b) (x, z) w =
      (fderiv ℝ (fun p : Plane × ℝ => E p.1 p.2 a) (x, z) w * conj (H x z b) +
        E x z a * conj (fderiv ℝ (fun p : Plane × ℝ => H p.1 p.2 b) (x, z) w)) -
      (fderiv ℝ (fun p : Plane × ℝ => E p.1 p.2 b) (x, z) w * conj (H x z a) +
        E x z b * conj (fderiv ℝ (fun p : Plane × ℝ => H p.1 p.2 a) (x, z) w)) := by
  have h1 := ((contDiff_mul_conj (hE a) (hH b)).differentiable one_ne_zero (x, z)).hasFDerivAt
  have h2 := ((contDiff_mul_conj (hE b) (hH a)).differentiable one_ne_zero (x, z)).hasFDerivAt
  have h : HasFDerivAt (flux E H a b)
      (fderiv ℝ (fun p : Plane × ℝ => E p.1 p.2 a * conj (H p.1 p.2 b)) (x, z) -
        fderiv ℝ (fun p : Plane × ℝ => E p.1 p.2 b * conj (H p.1 p.2 a)) (x, z)) (x, z) :=
    h1.sub h2
  rw [h.fderiv]
  exact congrArg₂ (fun s t : ℂ => s - t) (fderiv_mul_conj (hE a) (hH b) (x, z) w)
    (fderiv_mul_conj (hE b) (hH a) (x, z) w)

private lemma flux_periodic (h : MaxwellSolution Γ S ξ φ E H D B) (a b : Fin 3) (g : Γ) (x : Plane)
    (z : ℝ) : flux E H a b (x + g, z) = flux E H a b (x, z) := by
  have hφ : φ g * conj (φ g) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h.phase g]
    simp
  have e1 : ∀ k, E (x + g) z k = φ g * E x z k := fun k => congrFun (h.bloch_E g x z) k
  have e2 : ∀ k, H (x + g) z k = φ g * H x z k := fun k => congrFun (h.bloch_H g x z) k
  show E (x + g) z a * conj (H (x + g) z b) - E (x + g) z b * conj (H (x + g) z a) =
    E x z a * conj (H x z b) - E x z b * conj (H x z a)
  simp only [e1, e2, map_mul]
  linear_combination (E x z a * conj (H x z b) - E x z b * conj (H x z a)) * hφ

/-- The divergence of `E × H*`. -/
private lemma div_flux (h : MaxwellSolution Γ S ξ φ E H D B)
    (hE : ∀ k, ContDiff ℝ 1 fun p : Plane × ℝ => E p.1 p.2 k)
    (hH : ∀ k, ContDiff ℝ 1 fun p : Plane × ℝ => H p.1 p.2 k) (x : Plane) {z : ℝ} (hz : z < 0) :
    fderiv ℝ (flux E H 1 2) (x, z) (EuclideanSpace.single 0 1, 0) +
      fderiv ℝ (flux E H 2 0) (x, z) (EuclideanSpace.single 1 1, 0) +
      fderiv ℝ (flux E H 0 1) (x, z) (0, 1) = -(ξ : ℂ) * work E H D B (x, z) := by
  have dE : ∀ k, Differentiable ℝ fun p : Plane × ℝ => E p.1 p.2 k :=
    fun k => (hE k).differentiable one_ne_zero
  have dH : ∀ k, Differentiable ℝ fun p : Plane × ℝ => H p.1 p.2 k :=
    fun k => (hH k).differentiable one_ne_zero
  have f0 : partialPlane 1 E 2 x z - partialHeight E 1 x z = -(ξ : ℂ) * B x z 0 :=
    congrFun (h.faraday x z hz) 0
  have f1 : partialHeight E 0 x z - partialPlane 0 E 2 x z = -(ξ : ℂ) * B x z 1 :=
    congrFun (h.faraday x z hz) 1
  have f2 : partialPlane 0 E 1 x z - partialPlane 1 E 0 x z = -(ξ : ℂ) * B x z 2 :=
    congrFun (h.faraday x z hz) 2
  have a0 : partialPlane 1 H 2 x z - partialHeight H 1 x z = (ξ : ℂ) * D x z 0 :=
    congrFun (h.ampere x z hz) 0
  have a1 : partialHeight H 0 x z - partialPlane 0 H 2 x z = (ξ : ℂ) * D x z 1 :=
    congrFun (h.ampere x z hz) 1
  have a2 : partialPlane 0 H 1 x z - partialPlane 1 H 0 x z = (ξ : ℂ) * D x z 2 :=
    congrFun (h.ampere x z hz) 2
  rw [partialPlane_eq E 2 (dE 2), partialHeight_eq E 1 (dE 1)] at f0
  rw [partialHeight_eq E 0 (dE 0), partialPlane_eq E 2 (dE 2)] at f1
  rw [partialPlane_eq E 1 (dE 1), partialPlane_eq E 0 (dE 0)] at f2
  rw [partialPlane_eq H 2 (dH 2), partialHeight_eq H 1 (dH 1)] at a0
  rw [partialHeight_eq H 0 (dH 0), partialPlane_eq H 2 (dH 2)] at a1
  rw [partialPlane_eq H 1 (dH 1), partialPlane_eq H 0 (dH 0)] at a2
  have c0 := congrArg (starRingEnd ℂ) a0
  have c1 := congrArg (starRingEnd ℂ) a1
  have c2 := congrArg (starRingEnd ℂ) a2
  simp only [map_sub, map_mul, Complex.conj_ofReal] at c0 c1 c2
  rw [flux_fderiv hE hH, flux_fderiv hE hH, flux_fderiv hE hH]
  simp only [work, dotConj, Fin.sum_univ_three, map_add, map_mul, Complex.conj_conj]
  linear_combination conj (H x z 0) * f0 + conj (H x z 1) * f1 + conj (H x z 2) * f2 -
    E x z 0 * c0 - E x z 1 * c1 - E x z 2 * c2

private lemma integral_fderiv_zero [Countable Γ] (hS : IsAddFundamentalDomain Γ S volume)
    (hb : Bornology.IsBounded S) {F : Plane × ℝ → ℂ} (hF : ContDiff ℝ 1 F) (z : ℝ)
    (hp : ∀ (g : Γ) x, F (x + g, z) = F (x, z)) (v : Plane) :
    ∫ x in S, fderiv ℝ F (x, z) (v, 0) = 0 := by
  have hc : ContDiff ℝ 1 fun x : Plane => F (x, z) := hF.comp (contDiff_id.prodMk contDiff_const)
  have h := setIntegral_partial_eq_zero hS hb hc hp v
  have e : (fun x : Plane => fderiv ℝ F (x, z) (v, 0)) =
      fun x : Plane => fderiv ℝ (fun y : Plane => F (y, z)) x v :=
    funext fun x => (fderiv_slice (hF.differentiable one_ne_zero) x v z).symm
  rw [e]
  exact h

private lemma integral_add_three {μ : Measure Plane} {d₀ d₁ d₂ : Plane → ℂ} (i₀ : Integrable d₀ μ)
    (i₁ : Integrable d₁ μ) (i₂ : Integrable d₂ μ) (z₀ : ∫ x, d₀ x ∂μ = 0) (z₁ : ∫ x, d₁ x ∂μ = 0) :
    ∫ x, (d₀ x + d₁ x + d₂ x) ∂μ = ∫ x, d₂ x ∂μ := by
  have i₀₁ : Integrable (fun x => d₀ x + d₁ x) μ := i₀.add i₁
  have s₁ : ∫ x, (d₀ x + d₁ x + d₂ x) ∂μ = ∫ x, (d₀ x + d₁ x) ∂μ + ∫ x, d₂ x ∂μ :=
    integral_add i₀₁ i₂
  have s₂ : ∫ x, (d₀ x + d₁ x) ∂μ = ∫ x, d₀ x ∂μ + ∫ x, d₁ x ∂μ := integral_add i₀ i₁
  rw [s₁, s₂, z₀, z₁, add_zero, zero_add]

private lemma continuous_fderiv_slice {F : Plane × ℝ → ℂ} (hF : ContDiff ℝ 1 F) (z : ℝ)
    (w : Plane × ℝ) : Continuous fun x : Plane => fderiv ℝ F (x, z) w := by
  have h : Continuous fun x : Plane => fderiv ℝ F (x, z) :=
    (hF.continuous_fderiv one_ne_zero).comp (continuous_id.prodMk continuous_const)
  exact h.clm_apply continuous_const

/-- The derivative of the flux through a plane at the height `z < 0`. -/
private lemma integral_flux_deriv [Countable Γ] (hS : IsAddFundamentalDomain Γ S volume)
    (hb : Bornology.IsBounded S) (h : MaxwellSolution Γ S ξ φ E H D B)
    (hE : ∀ k, ContDiff ℝ 1 fun p : Plane × ℝ => E p.1 p.2 k)
    (hH : ∀ k, ContDiff ℝ 1 fun p : Plane × ℝ => H p.1 p.2 k) {z : ℝ} (hz : z < 0) :
    ∫ x in S, fderiv ℝ (flux E H 0 1) (x, z) (0, 1) =
      -(ξ : ℂ) * ∫ x in S, work E H D B (x, z) := by
  have z₀ := integral_fderiv_zero hS hb (flux_contDiff hE hH 1 2) z
    (fun g x => flux_periodic h 1 2 g x z) (EuclideanSpace.single 0 1)
  have z₁ := integral_fderiv_zero hS hb (flux_contDiff hE hH 2 0) z
    (fun g x => flux_periodic h 2 0 g x z) (EuclideanSpace.single 1 1)
  have h3 := integral_add_three
    (integrable_cell hb (continuous_fderiv_slice (flux_contDiff hE hH 1 2) z
      (EuclideanSpace.single 0 1, 0)))
    (integrable_cell hb (continuous_fderiv_slice (flux_contDiff hE hH 2 0) z
      (EuclideanSpace.single 1 1, 0)))
    (integrable_cell hb (continuous_fderiv_slice (flux_contDiff hE hH 0 1) z (0, 1))) z₀ z₁
  have e : (fun x : Plane => fderiv ℝ (flux E H 1 2) (x, z) (EuclideanSpace.single 0 1, 0) +
      fderiv ℝ (flux E H 2 0) (x, z) (EuclideanSpace.single 1 1, 0) +
      fderiv ℝ (flux E H 0 1) (x, z) (0, 1)) = fun x : Plane => -(ξ : ℂ) * work E H D B (x, z) :=
    funext fun x => div_flux h hE hH x hz
  rw [← h3, e]
  exact integral_const_mul _ _

/-! ### Private helpers: integrability -/

private lemma integrable_conj_mul {μ : Measure (Plane × ℝ)} {f g : Plane × ℝ → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : Integrable (fun p => conj (f p) * g p) μ :=
  hf.star.integrable_mul hg

private lemma integrable_dotConj {μ : Measure (Plane × ℝ)} {F G : VectorField}
    (hF : ∀ k, MemLp (fun p : Plane × ℝ => F p.1 p.2 k) 2 μ)
    (hG : ∀ k, MemLp (fun p : Plane × ℝ => G p.1 p.2 k) 2 μ) :
    Integrable (fun p : Plane × ℝ => dotConj (F p.1 p.2) (G p.1 p.2)) μ := by
  have h01 : Integrable (fun p : Plane × ℝ => conj (F p.1 p.2 0) * G p.1 p.2 0 +
      conj (F p.1 p.2 1) * G p.1 p.2 1) μ :=
    (integrable_conj_mul (hF 0) (hG 0)).add (integrable_conj_mul (hF 1) (hG 1))
  have h : Integrable (fun p : Plane × ℝ => conj (F p.1 p.2 0) * G p.1 p.2 0 +
      conj (F p.1 p.2 1) * G p.1 p.2 1 + conj (F p.1 p.2 2) * G p.1 p.2 2) μ :=
    h01.add (integrable_conj_mul (hF 2) (hG 2))
  have e : (fun p : Plane × ℝ => dotConj (F p.1 p.2) (G p.1 p.2)) =
      fun p : Plane × ℝ => conj (F p.1 p.2 0) * G p.1 p.2 0 +
        conj (F p.1 p.2 1) * G p.1 p.2 1 + conj (F p.1 p.2 2) * G p.1 p.2 2 := by
    funext p
    simp only [dotConj, Fin.sum_univ_three]
  rw [e]
  exact h

private lemma integrable_conj {μ : Measure (Plane × ℝ)} {f : Plane × ℝ → ℂ} (hf : Integrable f μ) :
    Integrable (fun p => conj (f p)) μ :=
  ((Complex.conjCLE : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ).integrable_comp hf

private lemma integrable_flux {μ : Measure (Plane × ℝ)}
    (hE : ∀ k, MemLp (fun p : Plane × ℝ => E p.1 p.2 k) 2 μ)
    (hH : ∀ k, MemLp (fun p : Plane × ℝ => H p.1 p.2 k) 2 μ) (a b : Fin 3) :
    Integrable (flux E H a b) μ := by
  have h1 : Integrable (fun p : Plane × ℝ => E p.1 p.2 a * conj (H p.1 p.2 b)) μ :=
    (hE a).integrable_mul (hH b).star
  have h2 : Integrable (fun p : Plane × ℝ => E p.1 p.2 b * conj (H p.1 p.2 a)) μ :=
    (hE b).integrable_mul (hH a).star
  exact h1.sub h2

private lemma re_arith (ξ : ℝ) (a b : ℂ) :
    (-conj (-(ξ : ℂ) * (b + conj a))).re = ξ * (a + b).re := by
  simp only [map_mul, map_neg, map_add, Complex.conj_conj, Complex.conj_ofReal, neg_mul, neg_neg,
    Complex.re_ofReal_mul, Complex.add_re, Complex.conj_re]
  ring

private lemma inner_tangential (x : Plane) :
    ⟪tangentialE E x, tangentialH H x⟫_ℂ = -conj (flux E H 0 1 (x, 0)) := by
  have e : ⟪tangentialE E x, tangentialH H x⟫_ℂ =
      conj (E x 0 0) * (-H x 0 1) + conj (E x 0 1) * H x 0 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply', RCLike.inner_apply']
    first
      | rfl
      | simp [tangentialE, tangentialH]
  rw [e]
  show _ = -conj (E x 0 0 * conj (H x 0 1) - E x 0 1 * conj (H x 0 0))
  simp only [map_sub, map_mul, Complex.conj_conj]
  ring

/-- The flux through the plane `z = 0`. -/
private lemma flux_at_zero [Countable Γ] (hS : IsAddFundamentalDomain Γ S volume)
    (hb : Bornology.IsBounded S) (h : MaxwellSolution Γ S ξ φ E H D B) :
    ∫ x in S, flux E H 0 1 (x, 0) =
      -(ξ : ℂ) * ∫ p, work E H D B p ∂(volume.restrict S).prod (volume.restrict (Iio (0 : ℝ))) := by
  have hE : ∀ k, ContDiff ℝ 1 fun p : Plane × ℝ => E p.1 p.2 k :=
    fun k => contDiff_pi.1 h.smooth_E k
  have hH : ∀ k, ContDiff ℝ 1 fun p : Plane × ℝ => H p.1 p.2 k :=
    fun k => contDiff_pi.1 h.smooth_H k
  have hP : ContDiff ℝ 1 (flux E H 0 1) := flux_contDiff hE hH 0 1
  have hP' : Continuous fun p : Plane × ℝ => fderiv ℝ (flux E H 0 1) p (0, 1) :=
    (hP.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hd : ∀ z : ℝ, HasDerivAt (fun z : ℝ => ∫ x in S, flux E H 0 1 (x, z))
      (∫ x in S, fderiv ℝ (flux E H 0 1) (x, z) (0, 1)) z := fun z =>
    hasDerivAt_setIntegral hb (F := fun x z => flux E H 0 1 (x, z))
      (F' := fun x z => fderiv ℝ (flux E H 0 1) (x, z) (0, 1)) hP.continuous hP'
      (fun x s => hasDerivAt_height (hP.differentiable one_ne_zero) x s) z
  have Iw : Integrable (work E H D B)
      ((volume.restrict S).prod (volume.restrict (Iio (0 : ℝ)))) :=
    (integrable_dotConj h.square_H h.square_B).add
      (integrable_conj (integrable_dotConj h.square_E h.square_D))
  have Iψ : Integrable (fun z : ℝ => ∫ x in S, work E H D B (x, z))
      (volume.restrict (Iio (0 : ℝ))) := Iw.integral_prod_right
  have Iψ' : IntegrableOn (fun z : ℝ => -(ξ : ℂ) * ∫ x in S, work E H D B (x, z))
      (Iio (0 : ℝ)) volume := Iψ.const_mul (-(ξ : ℂ))
  have IΦ : IntegrableOn (fun z : ℝ => ∫ x in S, flux E H 0 1 (x, z)) (Iio (0 : ℝ)) volume :=
    (integrable_flux h.square_E h.square_H 0 1).integral_prod_right
  have hEq : EqOn (fun z : ℝ => -(ξ : ℂ) * ∫ x in S, work E H D B (x, z))
      (fun z : ℝ => ∫ x in S, fderiv ℝ (flux E H 0 1) (x, z) (0, 1)) (Iio (0 : ℝ)) :=
    fun z hz => (integral_flux_deriv hS hb h hE hH hz).symm
  have IΦ' : IntegrableOn (fun z : ℝ => ∫ x in S, fderiv ℝ (flux E H 0 1) (x, z) (0, 1))
      (Iio (0 : ℝ)) volume := Iψ'.congr_fun hEq measurableSet_Iio
  have JΦ : IntegrableOn (fun z : ℝ => ∫ x in S, flux E H 0 1 (x, z)) (Iic (0 : ℝ)) volume :=
    (integrableOn_Iic_iff_integrableOn_Iio enorm_ne_top).2 IΦ
  have JΦ' : IntegrableOn (fun z : ℝ => ∫ x in S, fderiv ℝ (flux E H 0 1) (x, z) (0, 1))
      (Iic (0 : ℝ)) volume := (integrableOn_Iic_iff_integrableOn_Iio enorm_ne_top).2 IΦ'
  have hT : Tendsto (fun z : ℝ => ∫ x in S, flux E H 0 1 (x, z)) atBot (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (fun z _ => hd z) JΦ' JΦ
  have key : ∫ z in Iic (0 : ℝ), (∫ x in S, fderiv ℝ (flux E H 0 1) (x, z) (0, 1)) =
      (∫ x in S, flux E H 0 1 (x, 0)) - 0 :=
    integral_Iic_of_hasDerivAt_of_tendsto' (fun z _ => hd z) JΦ' hT
  have k1 : ∫ z in Iio (0 : ℝ), (-(ξ : ℂ) * ∫ x in S, work E H D B (x, z)) =
      ∫ z in Iio (0 : ℝ), (∫ x in S, fderiv ℝ (flux E H 0 1) (x, z) (0, 1)) :=
    setIntegral_congr_fun measurableSet_Iio hEq
  have k2 : ∫ z in Iio (0 : ℝ), (-(ξ : ℂ) * ∫ x in S, work E H D B (x, z)) =
      -(ξ : ℂ) * ∫ z in Iio (0 : ℝ), (∫ x in S, work E H D B (x, z)) :=
    integral_const_mul _ _
  have k3 : ∫ p, work E H D B p ∂(volume.restrict S).prod (volume.restrict (Iio (0 : ℝ))) =
      ∫ z in Iio (0 : ℝ), (∫ x in S, work E H D B (x, z)) := integral_prod_symm _ Iw
  rw [sub_zero, integral_Iic_eq_integral_Iio] at key
  rw [k3, ← k2, k1, key]

/-- Poynting's theorem: the energy that flows through the plane `z = 0` is the work done on the body. -/
theorem poynting [Countable Γ] (hS : IsAddFundamentalDomain Γ S volume) (hb : Bornology.IsBounded S)
    (h : MaxwellSolution Γ S ξ φ E H D B) :
    (∫ x in S, ⟪tangentialE E x, tangentialH H x⟫_ℂ).re = ξ * bodyWork S E H D B := by
  have Ia := integrable_dotConj h.square_E h.square_D
  have Ib := integrable_dotConj h.square_H h.square_B
  have hw : ∫ p, work E H D B p ∂(volume.restrict S).prod (volume.restrict (Iio (0 : ℝ))) =
      (∫ p, dotConj (H p.1 p.2) (B p.1 p.2)
        ∂(volume.restrict S).prod (volume.restrict (Iio (0 : ℝ)))) +
      conj (∫ p, dotConj (E p.1 p.2) (D p.1 p.2)
        ∂(volume.restrict S).prod (volume.restrict (Iio (0 : ℝ)))) := by
    have h1 := integral_add Ib (integrable_conj Ia)
    rw [integral_conj] at h1
    exact h1
  have hbw : bodyWork S E H D B =
      ((∫ p, dotConj (E p.1 p.2) (D p.1 p.2)
        ∂(volume.restrict S).prod (volume.restrict (Iio (0 : ℝ)))) +
      (∫ p, dotConj (H p.1 p.2) (B p.1 p.2)
        ∂(volume.restrict S).prod (volume.restrict (Iio (0 : ℝ))))).re :=
    congrArg Complex.re (integral_add Ia Ib)
  have hl : ∫ x in S, ⟪tangentialE E x, tangentialH H x⟫_ℂ =
      -conj (∫ x in S, flux E H 0 1 (x, 0)) := by
    have e : (fun x : Plane => ⟪tangentialE E x, tangentialH H x⟫_ℂ) =
        fun x : Plane => -conj (flux E H 0 1 (x, 0)) := funext fun x => inner_tangential x
    rw [e, integral_neg, integral_conj]
  rw [hl, flux_at_zero hS hb h, hw, hbw]
  exact re_arith ξ _ _

/-! ### Private helpers: orthonormal expansions -/

private lemma hasSum_inner_orthonormal {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {u : ι → V} (hu : Orthonormal ℂ u) {x y : ι → ℂ} {e h : V}
    (he : HasSum (fun j => x j • u j) e) (hh : HasSum (fun j => y j • u j) h) :
    HasSum (fun j => conj (x j) * y j) ⟪e, h⟫_ℂ := by
  have hx : ∀ j, ⟪u j, e⟫_ℂ = x j := by
    intro j
    have h1 : HasSum (fun i => ⟪u j, x i • u i⟫_ℂ) ⟪u j, e⟫_ℂ := (innerSL ℂ (u j)).hasSum he
    have h2 : HasSum (fun i => ⟪u j, x i • u i⟫_ℂ) ⟪u j, x j • u j⟫_ℂ :=
      hasSum_single j fun i hi => by
        rw [inner_smul_right, hu.inner_eq_zero (Ne.symm hi), mul_zero]
    rw [h1.unique h2, inner_smul_right, inner_self_eq_norm_sq_to_K, hu.1 j]
    simp
  have h3 : HasSum (fun j => ⟪e, y j • u j⟫_ℂ) ⟪e, h⟫_ℂ := (innerSL ℂ e).hasSum hh
  have e3 : (fun j => conj (x j) * y j) = fun j => ⟪e, y j • u j⟫_ℂ := by
    funext j
    rw [inner_smul_right, ← inner_conj_symm, hx, mul_comm]
  rw [e3]
  exact h3

private lemma re_inner_add_sub {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (a b : V) :
    (⟪a + b, a - b⟫_ℂ).re = ‖a‖ ^ 2 - ‖b‖ ^ 2 := by
  have h1 : ⟪a + b, a - b⟫_ℂ = ⟪a, a⟫_ℂ - ⟪a, b⟫_ℂ + (⟪b, a⟫_ℂ - ⟪b, b⟫_ℂ) := by
    rw [inner_add_left, inner_sub_right, inner_sub_right]
  have h2 : (⟪a, b⟫_ℂ).re = (⟪b, a⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) a b
  have h3 : (⟪a, a⟫_ℂ).re = ‖a‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) a
  have h4 : (⟪b, b⟫_ℂ).re = ‖b‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) b
  rw [h1, Complex.add_re, Complex.sub_re, Complex.sub_re]
  linarith

/-- Step 4: in the amplitudes of an orthonormal family of waves, `Re ⟨e, h⟩ = ‖a‖² - ‖b‖²`. -/
theorem norm_le_of_flux {ι : Type*} {u : ι → Lp (EuclideanSpace ℂ (Fin 2)) 2 (volume.restrict S)}
    (hu : Orthonormal ℂ u) {Y : ι → ℝ} (hY : ∀ j, 0 < Y j) {a b : Amp ι}
    {e h : Lp (EuclideanSpace ℂ (Fin 2)) 2 (volume.restrict S)}
    (he : HasSum (fun j => ((√(Y j))⁻¹ * (a j + b j) : ℂ) • u j) e)
    (hh : HasSum (fun j => (√(Y j) * (a j - b j) : ℂ) • u j) h) (hflux : 0 ≤ (⟪e, h⟫_ℂ).re) : ‖b‖ ≤ ‖a‖ := by
  have h1 := hasSum_inner_orthonormal hu he hh
  have h2 : HasSum (fun j => conj (a j + b j) * (a j - b j)) ⟪a + b, a - b⟫_ℂ := by
    have h := lp.hasSum_inner (𝕜 := ℂ) (a + b) (a - b)
    have e2 : (fun j => conj (a j + b j) * (a j - b j)) =
        fun j => ⟪(a + b : Amp ι) j, (a - b : Amp ι) j⟫_ℂ :=
      funext fun j => (RCLike.inner_apply' (a j + b j) (a j - b j)).symm
    rw [e2]
    exact h
  have e1 : (fun j => conj ((√(Y j) : ℂ)⁻¹ * (a j + b j)) * ((√(Y j) : ℂ) * (a j - b j))) =
      fun j => conj (a j + b j) * (a j - b j) := by
    funext j
    have hs : (√(Y j) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hY j)).ne'
    rw [map_mul, map_inv₀, Complex.conj_ofReal, mul_mul_mul_comm, inv_mul_cancel₀ hs, one_mul]
  have h1' : HasSum (fun j => conj (a j + b j) * (a j - b j)) ⟪e, h⟫_ℂ := by
    rw [← e1]
    simpa only [Complex.ofReal_inv] using h1
  rw [h1'.unique h2, re_inner_add_sub] at hflux
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)

end CasimirCeiling
