-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CasimirCeiling.Proofs.Response
public import CasimirCeiling.Proofs.Mirrors

/-!
# The hypotheses can hold together

Examples that satisfy all hypotheses of the theorems. For Sections 2 and 3: a period, the empty gap, and ideal mirrors.
For Section 4: a simple model in which `M₀` is the multiplication by `ξ²/c²`, so that the two bodies do not interact.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped InnerProductSpace

namespace CasimirCeiling

/-- There is a period: the reciprocal lattice `ℤ²` with the unit square as its zone. -/
theorem exists_period : Nonempty Period :=
  ⟨{ basis := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
     zone := ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
     isFundamental := ZSpan.isAddFundamentalDomain _ volume }⟩

/-- Ideal mirrors satisfy the hypotheses of Theorems 3.1, 3.2, 3.4 and Proposition 3.5, in every fluid and for every period. -/
theorem mirrors_satisfy (F : Fluid) (L : Period) :
    HasStaticLimit (electricMirror F L) (electricMirror F L) ∧ HasStaticLimit (electricMirror F L) (magneticMirror F L) ∧
      (electricMirror F L).Uniform ∧ (magneticMirror F L).Uniform := by
  refine ⟨hasStaticLimit_electric F L, hasStaticLimit_mixed F L, fun ξ _ q i j h => ?_, fun ξ _ q i j h => ?_⟩
  · have h1 : i ≠ j := fun h2 => h (congrArg Prod.fst h2)
    simp [electricMirror, entry, h1]
  · have h1 : i ≠ j := fun h2 => h (congrArg Prod.fst h2)
    simp [magneticMirror, entry, h1]

/-- For every period there is a bounded cell of the lattice of periods. -/
theorem exists_cell (L : Period) :
    ∃ cell : Set Plane, IsAddFundamentalDomain L.lattice cell volume ∧ Bornology.IsBounded cell := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  let B : LinearMap.BilinForm ℝ Plane := (2 * Real.pi)⁻¹ • innerₗ Plane
  have hBa : ∀ x y : Plane, B x y = (2 * Real.pi)⁻¹ * inner ℝ x y := fun x y => rfl
  have h0 : ∀ x : Plane, B x x = 0 → x = 0 := fun x hx => by
    rw [hBa, mul_eq_zero, inv_eq_zero] at hx
    exact inner_self_eq_zero.1 (hx.resolve_left hpi)
  have hB : B.Nondegenerate := ⟨fun x hx => h0 x (hx x), fun x hx => h0 x (hx x)⟩
  let a := B.dualBasis hB L.basis
  have h : L.lattice = (Submodule.span ℤ (Set.range a)).toAddSubgroup := by
    rw [← B.dualSubmodule_span_of_basis hB L.basis]
    ext x
    rw [Submodule.mem_toAddSubgroup, LinearMap.BilinForm.mem_dualSubmodule]
    constructor
    · intro hx y hy
      obtain ⟨n, hn⟩ := hx ⟨y, hy⟩
      refine Submodule.mem_one.2 ⟨n, ?_⟩
      rw [hBa, hn, inv_mul_cancel_left₀ hpi]
      rfl
    · intro hx G
      obtain ⟨n, hn⟩ := Submodule.mem_one.1 (hx G G.2)
      refine ⟨n, ?_⟩
      rw [hBa, eq_inv_mul_iff_mul_eq₀ hpi] at hn
      exact hn.symm
  refine ⟨ZSpan.fundamentalDomain a, ?_, ZSpan.fundamentalDomain_isBounded a⟩
  rw [h]
  exact ZSpan.isAddFundamentalDomain' a volume

/-- The multiplication by `ξ²/c²` on all fields has the properties of `FreeOperator`. -/
def scalarOperator (L : Period) {cell : Set Plane} (hcell : IsAddFundamentalDomain L.lattice cell volume)
    (hb : Bornology.IsBounded cell) {c : ℝ} (hc : 0 < c) : FreeOperator L cell c where
  isCell := hcell
  bounded := hb
  dom _ _ := ⊤
  op ξ _ := (((ξ / c) ^ 2 : ℝ) : ℂ) • Submodule.subtype ⊤
  symmetric ξ q u v := by
    simp only [LinearMap.smul_apply, Submodule.subtype_apply, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  lower ξ q u := by
    simp only [LinearMap.smul_apply, Submodule.subtype_apply, inner_smul_right, Complex.re_ofReal_mul]
    exact le_of_eq (congrArg _ (inner_self_eq_norm_sq (𝕜 := ℂ) (u : Field cell)).symm)
  onto ξ hξ q f := by
    have h : (((ξ / c) ^ 2 : ℝ) : ℂ) ≠ 0 := by
      have := div_pos hξ hc
      exact_mod_cast (pow_pos this 2).ne'
    refine ⟨⟨((((ξ / c) ^ 2 : ℝ) : ℂ))⁻¹ • f, trivial⟩, ?_⟩
    simp only [LinearMap.smul_apply, Submodule.subtype_apply]
    rw [smul_smul, mul_inv_cancel₀ h, one_smul]
  speed_pos := hc

/-- The square root that `traceWith` uses, by its properties. -/
private lemma exists_root {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {δ : H →L[ℂ] H}
    (hδ : 0 ≤ δ) : ∃ R : H →L[ℂ] H, (∀ x y, ⟪R x, y⟫_ℂ = ⟪x, R y⟫_ℂ) ∧ (∀ x, R (R x) = δ x) ∧
      ∀ {I : Type*} (b : HilbertBasis I ℂ H) (A : H →L[ℂ] H), (∀ g, A (R g) = 0) →
        traceWith b A δ = 0 ∧ TraceConverges b A δ := by
  refine ⟨CFC.sqrt δ, ?_, fun x => ?_, fun b A hA => ?_⟩
  · exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1
      (ContinuousLinearMap.nonneg_iff_isPositive.1 (CFC.sqrt_nonneg δ)).isSelfAdjoint
  · have h := congrArg (fun T : H →L[ℂ] H => T x) (CFC.sqrt_mul_sqrt_self δ hδ)
    exact h
  · constructor
    · simp only [traceWith, hA, inner_zero_right, Complex.zero_re, tsum_zero]
    · simp only [TraceConverges, hA, inner_zero_right, Complex.zero_re]
      exact summable_zero

/-- For the scalar model the response of the other body does not change the answer to a source in the first body. -/
private lemma inverse_sub_eq_zero (L : Period) {cell : Set Plane}
    (hcell : IsAddFundamentalDomain L.lattice cell volume) (hb : Bornology.IsBounded cell) {c : ℝ} (hc : 0 < c)
    {μ₀ ξ : ℝ} (hξ : 0 < ξ) (q : Plane) {S S' : Set Space} (hS : MeasurableSet S) (hd : ∀ x, x ∈ S' → x ∉ S)
    {A K' G G₁₂ : Field cell →L[ℂ] Field cell} (hA : ActsIn A S) (hK' : ActsIn K' S')
    (hi : (scalarOperator L hcell hb hc).Invertible μ₀ ξ q (A + K'))
    (hG : (scalarOperator L hcell hb hc).IsInverse μ₀ ξ q A G)
    (hG₁₂ : (scalarOperator L hcell hb hc).IsInverse μ₀ ξ q (A + K') G₁₂) {f : Field cell}
    (hf : ∀ᵐ x ∂(volume.restrict cell).prod (volume : Measure ℝ), x ∉ S → f x = 0) : (G₁₂ - G) f = 0 := by
  have hm : (((ξ / c) ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (pow_pos (div_pos hξ hc) 2).ne'
  obtain ⟨u, hu, hue⟩ := hG f
  obtain ⟨v, hv, hve⟩ := hG₁₂ f
  change (((ξ / c) ^ 2 : ℝ) : ℂ) • (u : Field cell) + (μ₀ : ℂ) • A u = f at hue
  have hu0 : ∀ᵐ x ∂(volume.restrict cell).prod (volume : Measure ℝ), x ∉ S → (u : Field cell) x = 0 := by
    have h1 := Lp.coeFn_add ((((ξ / c) ^ 2 : ℝ) : ℂ) • (u : Field cell)) ((μ₀ : ℂ) • A u)
    rw [hue] at h1
    filter_upwards [h1, Lp.coeFn_smul (((ξ / c) ^ 2 : ℝ) : ℂ) (u : Field cell), Lp.coeFn_smul (μ₀ : ℂ) (A u), hA.2 u, hf]
      with x h2 h3 h4 h5 h6 hx
    rw [h6 hx, Pi.add_apply, h3, h4, Pi.smul_apply, Pi.smul_apply, h5 hx, smul_zero, add_zero] at h2
    exact (smul_eq_zero.1 h2.symm).resolve_left hm
  have hKu : K' u = 0 := hK'.1 u (by
    filter_upwards [hu0] with x h1 hx
    exact h1 (hd x hx))
  obtain ⟨b, hb0, hlow, -⟩ := hi
  have hw := hlow (v - u)
  have hz : (scalarOperator L hcell hb hc).op ξ q (v - u) + (μ₀ : ℂ) • (A + K') ((v - u : _) : Field cell) = 0 := by
    have e1 : (scalarOperator L hcell hb hc).op ξ q u + (μ₀ : ℂ) • (A + K') (u : Field cell) = f := by
      rw [ContinuousLinearMap.add_apply, hKu, add_zero]
      exact hue
    rw [map_sub, Submodule.coe_sub, map_sub, smul_sub, sub_add_sub_comm, hve, e1, sub_self]
  rw [hz, inner_zero_right, Complex.zero_re] at hw
  have h1 : ‖((v - u : _) : Field cell)‖ = 0 := by
    have := sq_nonneg ‖((v - u : _) : Field cell)‖
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by nlinarith) this)
  rw [norm_eq_zero, Submodule.coe_sub, sub_eq_zero] at h1
  rw [ContinuousLinearMap.sub_apply, ← hu, ← hv, h1, sub_self]

/-- The square root of a positive operator that acts in `S` has values that vanish outside `S`. -/
private lemma root_vanishes {cell : Set Plane} {S : Set Space} (hS : MeasurableSet S)
    {δ R : Field cell →L[ℂ] Field cell} (hδ : ActsIn δ S) (h1 : ∀ x y, ⟪R x, y⟫_ℂ = ⟪x, R y⟫_ℂ)
    (h2 : ∀ x, R (R x) = δ x) (g : Field cell) :
    ∀ᵐ x ∂(volume.restrict cell).prod (volume : Measure ℝ), x ∉ S → R g x = 0 := by
  let w : Field cell := ((Lp.memLp (R g)).indicator hS.compl.nullMeasurableSet).toLp _
  have hw : ∀ᵐ x ∂(volume.restrict cell).prod (volume : Measure ℝ), w x = Sᶜ.indicator (R g) x :=
    MemLp.coeFn_toLp _
  have hδw : δ w = 0 := hδ.1 w (by
    filter_upwards [hw] with x h3 hx
    rw [h3, indicator_of_notMem (by simpa using hx)])
  have hRw : R w = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ), h1, h2, hδw, inner_zero_right]
  have hin : ⟪w, R g⟫_ℂ = ⟪w, w⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hw] with x h3
    by_cases hx : x ∈ S
    · rw [h3, indicator_of_notMem (by simpa using hx), inner_zero_left, inner_zero_left]
    · have h4 : w x = R g x := by rw [h3, indicator_of_mem (by simpa using hx)]
      rw [h4]
  have hw0 : w = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ), ← hin, ← h1, hRw, inner_zero_left]
  filter_upwards [hw, (Lp.ext_iff.1 hw0).trans (Lp.coeFn_zero _ _ _)] with x h3 h4 hx
  rw [h3, indicator_of_mem (by simpa using hx)] at h4
  simpa using h4

private lemma ActsIn.add_smul {cell : Set Plane} {S : Set Space} {K δ : Field cell →L[ℂ] Field cell} (hK : ActsIn K S)
    (hδ : ActsIn δ S) (s : ℂ) : ActsIn (K + s • δ) S := by
  refine ⟨fun u hu => ?_, fun u => ?_⟩
  · rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, hK.1 u hu, hδ.1 u hu, smul_zero, add_zero]
  · filter_upwards [hK.2 u, hδ.2 u, Lp.coeFn_add (K u) (s • δ u), Lp.coeFn_smul s (δ u)] with x h1 h2 h3 h4 hx
    change (K u + s • δ u) x = 0
    rw [h3, Pi.add_apply, h4, Pi.smul_apply, h1 hx, h2 hx, smul_zero, add_zero]

/-- With this operator the two bodies do not interact, and `Λ = 0` satisfies the published formula for the change of the
free energy. So the hypotheses of Theorem 4.1 and Corollary 4.2 do not contradict each other. -/
theorem changeFormula_scalar (L : Period) {cell : Set Plane} (hcell : IsAddFundamentalDomain L.lattice cell volume)
    (hb : Bornology.IsBounded cell) {c : ℝ} (hc : 0 < c) {μ₀ ξ d : ℝ} (hμ : 0 < μ₀) (hξ : 0 < ξ) (q : Plane) {I : Type*}
    (b : HilbertBasis I ℂ (Field cell)) :
    ChangeFormula (scalarOperator L hcell hb hc) μ₀ ξ q d b fun _ _ => 0 := by
  intro hd K K' δ G G₁₂ _ _ hδ s _ _ _ hi hG hG₁₂
  obtain ⟨R, h1, h2, h3⟩ := exists_root hδ
  have hb1 : MeasurableSet below := measurableSet_lt measurable_snd measurable_const
  have hb2 : MeasurableSet (above d) := measurableSet_lt measurable_const measurable_snd
  have key : ∀ S S' : Set Space, MeasurableSet S → (∀ x, x ∈ S' → x ∉ S) → ActsIn K S → ActsIn δ S → ActsIn K' S' →
      traceWith b (G₁₂ - G) δ = 0 ∧ TraceConverges b (G₁₂ - G) δ := fun S S' hS hSS' hK hδS hK' =>
    h3 b _ fun g => inverse_sub_eq_zero L hcell hb hc hξ q hS hSS' (hK.add_smul hδS s) hK' hi hG hG₁₂
      (root_vanishes hS hδS h1 h2 g)
  refine ⟨fun a1 a2 a3 => ?_, fun a1 a2 a3 => ?_⟩
  · obtain ⟨t1, t2⟩ := key below (above d) hb1 (fun x hx hx' => lt_asymm hd (lt_trans hx hx')) a1 a2 a3
    refine ⟨t2, ?_⟩
    rw [t1, mul_zero]
    exact hasDerivWithinAt_const _ _ _
  · obtain ⟨t1, t2⟩ := key (above d) below hb2 (fun x hx hx' => lt_asymm hd (lt_trans hx' hx)) a1 a2 a3
    refine ⟨t2, ?_⟩
    rw [t1, mul_zero]
    exact hasDerivWithinAt_const _ _ _

end CasimirCeiling
