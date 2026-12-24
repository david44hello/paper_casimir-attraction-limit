-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CasimirCeiling.Defs.Main
public import CasimirCeiling.Proofs.Sections

/-!
# The reflection operators are contractions

Lemma 2.1.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ComplexConjugate

namespace CasimirCeiling

variable {F : Fluid} {L : Period}

/-- Lemma 2.1: a body that supplies no energy reflects no more than it receives. -/
theorem norm_refl_le (B : Body F L) {ξ : ℝ} (hξ : 0 < ξ) (q : Plane) (a : Amp L.Wave) :
    ‖B.refl ξ q a‖ ≤ ‖a‖ := by
  have hκ : ∀ j : L.Wave, 0 < L.decay F ξ q j := fun j => by
    have := mul_pos (mul_pos (F.ε_pos ξ hξ) (F.μ_pos ξ hξ)) (pow_pos hξ 2)
    exact Real.sqrt_pos.2 (by positivity)
  have hY : ∀ j : L.Wave, 0 < L.admittance F ξ q j := by
    rintro ⟨G, s⟩
    have h := hκ (G, s)
    have h1 := F.ε_pos ξ hξ
    have h2 := F.μ_pos ξ hξ
    cases s
    · exact div_pos h (mul_pos h2 hξ)
    · exact div_pos (mul_pos h1 hξ) h
  set b := B.refl ξ q a with hb
  have hterm : ∀ j, conj (((√(L.admittance F ξ q j))⁻¹ : ℂ) * (a j + b j)) *
      ((√(L.admittance F ξ q j) : ℂ) * (a j - b j)) = conj (a j + b j) * (a j - b j) := by
    intro j
    have h : ((√(L.admittance F ξ q j) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (hY j)).ne'
    rw [map_mul, map_inv₀, Complex.conj_ofReal]
    field_simp
  have hp := B.passive ξ hξ q a
  rw [← hb] at hp
  simp only [hterm] at hp
  have hin : HasSum (fun j => conj ((a + b) j) * (a - b) j) (inner ℂ (a + b) (a - b)) := by
    have := lp.hasSum_inner (𝕜 := ℂ) (a + b) (a - b)
    refine this.congr_fun fun j => ?_
    rw [RCLike.inner_apply, mul_comm]
  have hin' : (∑' j, conj (a j + b j) * (a j - b j)) = inner ℂ (a + b) (a - b) := by
    simpa using hin.tsum_eq
  rw [hin'] at hp
  have hre : (inner ℂ (a + b) (a - b)).re = ‖a‖ ^ 2 - ‖b‖ ^ 2 := by
    rw [inner_add_left, inner_sub_right, inner_sub_right]
    have h1 : (inner ℂ a a).re = ‖a‖ ^ 2 := by
      simpa using inner_self_eq_norm_sq (𝕜 := ℂ) a
    have h2 : (inner ℂ b b).re = ‖b‖ ^ 2 := by
      simpa using inner_self_eq_norm_sq (𝕜 := ℂ) b
    have h3 : (inner ℂ a b).re = (inner ℂ b a).re := by
      simpa using inner_re_symm (𝕜 := ℂ) a b
    simp only [Complex.add_re, Complex.sub_re]
    linarith
  rw [hre] at hp
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by linarith)

theorem isContraction_refl (B : Body F L) {ξ : ℝ} (hξ : 0 < ξ) (q : Plane) : IsContraction (B.refl ξ q) :=
  norm_refl_le B hξ q

end CasimirCeiling
