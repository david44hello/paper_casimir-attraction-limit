-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CasimirCeiling.Proofs.Response
public import CasimirCeiling.Proofs.Assemble

/-!
# From one frequency to the free energy

Step 3 of Theorem 4.1, and the free energy of bodies whose scattering is described by responses.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped InnerProductSpace

namespace CasimirCeiling

variable (C : Constants) (L : Period) {cell : Set Plane} {c μ₀ T d : ℝ} {I : Type*}

/-- Step 3 of Theorem 4.1 at one frequency: raise `K₁` to `D₁`, then `K₂` to `D₂`. -/
theorem density_step {ξ : ℝ} {q : Plane} (hd : 0 < d) (hμ : 0 < μ₀) {M : FreeOperator L cell c}
    {b : HilbertBasis I ℂ (Field cell)}
    {Λ : (Field cell →L[ℂ] Field cell) → (Field cell →L[ℂ] Field cell) → ℝ} (hΛ : ChangeFormula M μ₀ ξ q d b Λ)
    {K₁ K₂ D₁ D₂ : Field cell →L[ℂ] Field cell}
    (hK₁ : IsSelfAdjoint K₁ ∧ K₁ ≤ D₁ ∧ M.Invertible μ₀ ξ q K₁ ∧ ActsIn K₁ below)
    (hK₂ : 0 ≤ K₂ ∧ K₂ ≤ D₂ ∧ M.Invertible μ₀ ξ q K₂ ∧ ActsIn K₂ (above d))
    (hD : 0 ≤ D₁) (hs₁ : ActsIn D₁ below) (hs₂ : ActsIn D₂ (above d)) : Λ D₁ D₂ ≤ Λ K₁ K₂ := by
  have h : M.Invertible μ₀ ξ q D₁ := by simpa using invertible_add hμ hK₁.2.2.1 (sub_nonneg.2 hK₁.2.1)
  exact (response_antitone_above hd hμ hΛ (IsSelfAdjoint.of_nonneg hK₂.1) hD hK₂.2.1 hK₂.2.2.1 h hK₂.2.2.2 hs₂ hs₁).trans
    (response_antitone_below hd hμ hΛ hK₁.1 hK₂.1 hK₁.2.1 hK₁.2.2.1 hK₂.2.2.1 hK₁.2.2.2 hs₁ hK₂.2.2.2)

/-- The multiplication by a function that is not negative is a positive operator. -/
theorem IsMultiplication.nonneg {A : Field cell →L[ℂ] Field cell} {ρ : Space → ℝ}
    (hA : IsMultiplication A fun x => ρ x • 1) (h : ∀ x, 0 ≤ ρ x) : 0 ≤ A := by
  refine multiplication_mono (χ := fun _ => 0) (χ' := fun x => ρ x • 1) (fun u => ?_) hA (Eventually.of_forall fun x => ?_)
  · filter_upwards [Lp.coeFn_zero (EuclideanSpace ℂ (Fin 3)) 2 ((volume.restrict cell).prod (volume : Measure ℝ))]
      with x hx
    simpa using hx
  · simpa using Matrix.PosSemidef.one.smul (h x)

/-- For bodies whose scattering is represented by responses, the two forms of the free energy agree. -/
theorem freeEnergy_eq_responseEnergy (hT : 0 ≤ T) {F : Fluid} {B₁ B₂ : Body F L}
    {Λ : ℝ → Plane → (Field cell →L[ℂ] Field cell) → (Field cell →L[ℂ] Field cell) → ℝ}
    {K₁ K₂ : ℝ → Plane → Field cell →L[ℂ] Field cell} (h : Represents B₁ B₂ d Λ K₁ K₂) :
    freeEnergy C B₁ B₂ T d = responseEnergy C L Λ K₁ K₂ T := by
  have h1 : ∀ ξ, 0 < ξ → zoneLogDet B₁ B₂ d ξ = responseMean L Λ K₁ K₂ ξ := fun ξ hξ => by
    simp only [zoneLogDet, responseMean, h ξ hξ]
  have h2 : staticLogDet B₁ B₂ d = limUnder (𝓝[>] 0) (responseMean L Λ K₁ K₂) := by
    unfold staticLogDet limUnder
    congr 1
    refine Filter.map_congr ?_
    filter_upwards [self_mem_nhdsWithin] with ξ hξ
    exact h1 ξ hξ
  unfold freeEnergy responseEnergy Constants.thermalSum
  rw [h2]
  split_ifs with h0
  · rw [setIntegral_congr_fun measurableSet_Ioi fun ξ hξ => h1 ξ hξ]
  · have hpos : ∀ n : ℕ, 0 < C.freq T (n + 1) := fun n => by
      have := C.hbar_pos
      have := C.kB_pos
      have := lt_of_le_of_ne hT (Ne.symm h0)
      have := Real.pi_pos
      unfold Constants.freq
      positivity
    simp only [h1 _ (hpos _)]

/-- For passive bodies represented by responses all sums and integrals converge. -/
theorem responseConverges (hT : 0 ≤ T) (hd : 0 < d) {F : Fluid} {B₁ B₂ : Body F L}
    {Λ : ℝ → Plane → (Field cell →L[ℂ] Field cell) → (Field cell →L[ℂ] Field cell) → ℝ}
    {K₁ K₂ : ℝ → Plane → Field cell →L[ℂ] Field cell} (h : Represents B₁ B₂ d Λ K₁ K₂)
    (hs : 0 < T → HasStaticLimit B₁ B₂) : ResponseConverges C L Λ K₁ K₂ T := by
  have h1 : ∀ ξ, 0 < ξ → zoneLogDet B₁ B₂ d ξ = responseMean L Λ K₁ K₂ ξ := fun ξ hξ => by
    simp only [zoneLogDet, responseMean, h ξ hξ]
  obtain ⟨c1, c2, c3⟩ := scattering_converges C (T := T) B₁ B₂ hd
  refine ⟨fun ξ hξ => ?_, fun _ => ?_, fun h0 => ⟨?_, ?_⟩⟩
  · simpa only [h ξ hξ] using c1 ξ hξ
  · exact c3.congr_fun (fun ξ hξ => h1 ξ hξ) measurableSet_Ioi
  · refine (c2 h0).congr fun n => (h1 _ ?_)
    have := C.hbar_pos
    have := C.kB_pos
    have := Real.pi_pos
    unfold Constants.freq
    positivity
  · obtain ⟨ℓ, hℓ⟩ := hs h0 d hd
    refine ⟨ℓ, hℓ.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ξ hξ
    exact h1 ξ hξ

end CasimirCeiling
