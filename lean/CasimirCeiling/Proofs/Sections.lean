-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CasimirCeiling.Defs.Main
public import CasimirCeiling.Proofs.Loewner

/-!
# From finitely many waves to all waves

Diagonal operators, finite sections of contractions, and the bound of the principal minors of a round trip by the
product of the decay factors.
-/

@[expose] public section

noncomputable section

open Matrix Filter Topology
open scoped ComplexOrder

namespace CasimirCeiling

variable {ι : Type*}

/-- `R` does not increase the norm. -/
def IsContraction (R : Amp ι →ₗ[ℂ] Amp ι) : Prop := ∀ a, ‖R a‖ ≤ ‖a‖

/-- The matrix of `R` between the finitely many waves of `S`. -/
def sect (R : Amp ι →ₗ[ℂ] Amp ι) (S : Finset ι) : Matrix S S ℂ := Matrix.of fun i j => entry R i j

/-- The round trip with complex factors `p`. -/
def roundTripC (p : ι → ℂ) (R₁ R₂ : Amp ι →ₗ[ℂ] Amp ι) (i j : ι) : ℂ :=
  p i * ∑' k, entry R₁ i k * p k * entry R₂ k j

theorem roundTrip_eq (p : ι → ℝ) (R₁ R₂ : Amp ι →ₗ[ℂ] Amp ι) :
    roundTrip p R₁ R₂ = roundTripC (fun j => (p j : ℂ)) R₁ R₂ := rfl

/-! ### Private helpers -/

private lemma two_toReal : (2 : ENNReal).toReal = ((2 : ℕ) : ℝ) := by simp

private lemma two_toReal_pos : 0 < (2 : ENNReal).toReal := by
  rw [two_toReal]; norm_num

private lemma sum_sq_le_norm_sq (a : Amp ι) (S : Finset ι) : ∑ i ∈ S, ‖a i‖ ^ 2 ≤ ‖a‖ ^ 2 := by
  have h := lp.sum_rpow_le_norm_rpow (E := fun _ : ι => ℂ) (p := 2) two_toReal_pos a S
  rw [two_toReal] at h
  simpa only [Real.rpow_natCast] using h

private lemma summable_sq (a : Amp ι) : Summable fun k => ‖a k‖ ^ 2 := by
  have h := (lp.memℓp a).summable two_toReal_pos
  rw [two_toReal] at h
  simpa only [Real.rpow_natCast] using h

private lemma norm_coord_le (a : Amp ι) (i : ι) : ‖a i‖ ≤ ‖a‖ :=
  lp.norm_apply_le_norm (E := fun _ : ι => ℂ) (p := 2) (by simp) a i

/-- The coordinate `i` of `R a` as a linear functional of `a`. -/
private lemma exists_coord (R : Amp ι →ₗ[ℂ] Amp ι) (i : ι) :
    ∃ φ : Amp ι →ₗ[ℂ] ℂ, ∀ a, φ a = (R a) i :=
  ⟨{ toFun := fun a => (R a) i
     map_add' := fun a b => congrArg (fun w : Amp ι => w i) (map_add R a b)
     map_smul' := fun c a => congrArg (fun w : Amp ι => w i) (map_smul R c a) }, fun _ => rfl⟩

open scoped Classical in
private lemma single_eq (j : ι) (z : ℂ) :
    (lp.single 2 j z : Amp ι) = z • (lp.single 2 j (1 : ℂ) : Amp ι) :=
  (congrArg (fun w : ℂ => (lp.single 2 j w : Amp ι)) (mul_one z).symm).trans
    (lp.single_smul (E := fun _ : ι => ℂ) 2 j z (1 : ℂ))

open scoped Classical in
private lemma apply_single (R : Amp ι →ₗ[ℂ] Amp ι) (i j : ι) (z : ℂ) :
    (R (lp.single 2 j z : Amp ι)) i = entry R i j * z := by
  obtain ⟨φ, hφ⟩ := exists_coord R i
  have h1 : φ (lp.single 2 j (1 : ℂ) : Amp ι) = entry R i j := hφ _
  rw [← hφ, single_eq, map_smul, h1, smul_eq_mul, mul_comm]

private lemma exists_basis (j : ι) :
    ∃ e : Amp ι, ∀ (R : Amp ι →ₗ[ℂ] Amp ι) (i : ι), entry R i j = (R e) i := by
  classical
  exact ⟨lp.single 2 j (1 : ℂ), fun _ _ => rfl⟩

open scoped Classical in
private lemma exists_fin (f : ι → ℂ) (S : Finset ι) :
    ∃ a : Amp ι, ‖a‖ ^ 2 = ∑ j ∈ S, ‖f j‖ ^ 2 ∧
      ∀ (R : Amp ι →ₗ[ℂ] Amp ι) (i : ι), (R a) i = ∑ j ∈ S, entry R i j * f j := by
  refine ⟨∑ j ∈ S, (lp.single 2 j (f j) : Amp ι), ?_, fun R i => ?_⟩
  · have h := lp.norm_sum_single (E := fun _ : ι => ℂ) (p := 2) two_toReal_pos f S
    rw [two_toReal] at h
    simpa only [Real.rpow_natCast] using h
  · obtain ⟨φ, hφ⟩ := exists_coord R i
    rw [← hφ, map_sum]
    exact Finset.sum_congr rfl fun j _ => (hφ _).trans (apply_single R i j (f j))

open scoped Classical in
private lemma hasSum_apply {R : Amp ι →ₗ[ℂ] Amp ι} (hR : IsContraction R) (b : Amp ι) (i : ι) :
    HasSum (fun k => entry R i k * b k) ((R b) i) := by
  obtain ⟨φ, hφ⟩ := exists_coord R i
  have hb : ∀ a, ‖φ a‖ ≤ 1 * ‖a‖ := fun a => by
    rw [hφ, one_mul]
    exact (norm_coord_le (R a) i).trans (hR a)
  have hs : HasSum (fun k => (lp.single 2 k (b k) : Amp ι)) b :=
    lp.hasSum_single (E := fun _ : ι => ℂ) (p := 2) (by simp) b
  have h : HasSum (fun k => φ (lp.single 2 k (b k) : Amp ι)) (φ b) :=
    (φ.mkContinuous 1 hb).hasSum hs
  have e : (fun k => φ (lp.single 2 k (b k) : Amp ι)) = fun k => entry R i k * b k :=
    funext fun k => (hφ _).trans (apply_single R i k (b k))
  rw [e, hφ] at h
  exact h

private lemma star_dot {m : Type*} [Fintype m] (v : m → ℂ) :
    star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
  rw [dotProduct, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_pow]
  exact Complex.conj_mul' (v i)

private lemma posSemidef_one_sub {m : Type*} [Fintype m] [DecidableEq m] (T : Matrix m m ℂ)
    (h : ∀ x : m → ℂ, ∑ i, ‖(T *ᵥ x) i‖ ^ 2 ≤ ∑ i, ‖x i‖ ^ 2) : (1 - Tᴴ * T).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_one.sub (Matrix.isHermitian_conjTranspose_mul_self T)) fun x => ?_
  have e : star x ⬝ᵥ ((1 - Tᴴ * T) *ᵥ x) = star x ⬝ᵥ x - star (T *ᵥ x) ⬝ᵥ (T *ᵥ x) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec (star x) Tᴴ, Matrix.vecMul_conjTranspose, star_star]
  rw [e, star_dot, star_dot, ← Complex.ofReal_sub]
  exact Complex.zero_le_real.2 (sub_nonneg.2 (h x))

private lemma posSemidef_flip {m : Type*} [Fintype m] [DecidableEq m] (T : Matrix m m ℂ)
    (h : (1 - Tᴴ * T).PosSemidef) : (1 - T * Tᴴ).PosSemidef := by
  letI hinv : Invertible (1 : Matrix m m ℂ) := ⟨1, Matrix.mul_one _, Matrix.one_mul _⟩
  have hone : (1 : Matrix m m ℂ).PosDef := Matrix.PosDef.one
  have h0 : (1 - Tᴴ * (1 : Matrix m m ℂ)⁻¹ * T).PosSemidef := by
    rw [inv_one, Matrix.mul_one]
    exact h
  have h1 : (Matrix.fromBlocks (1 : Matrix m m ℂ) T Tᴴ (1 : Matrix m m ℂ)).PosSemidef :=
    (Matrix.PosDef.fromBlocks₁₁ T (1 : Matrix m m ℂ) hone).2 h0
  have h2 : (1 - T * (1 : Matrix m m ℂ)⁻¹ * Tᴴ).PosSemidef :=
    (Matrix.PosDef.fromBlocks₂₂ (1 : Matrix m m ℂ) T hone).1 h1
  rw [inv_one, Matrix.mul_one] at h2
  exact h2

private lemma sect_sum_le {R : Amp ι →ₗ[ℂ] Amp ι} (hR : IsContraction R) (S : Finset ι)
    (x : S → ℂ) : ∑ i : S, ‖(sect R S *ᵥ x) i‖ ^ 2 ≤ ∑ i : S, ‖x i‖ ^ 2 := by
  classical
  obtain ⟨f, hf⟩ : ∃ f : ι → ℂ, ∀ i : S, f i = x i :=
    ⟨fun i => if h : i ∈ S then x ⟨i, h⟩ else 0, fun i => by simp⟩
  obtain ⟨a, ha, haR⟩ := exists_fin f S
  have h1 : ∀ i : S, (sect R S *ᵥ x) i = (R a) i := fun i => by
    refine Eq.trans ?_ ((haR R i).trans (Finset.sum_coe_sort S (fun j => entry R i j * f j)).symm).symm
    change ∑ j : S, entry R i j * x j = ∑ j : S, entry R i j * f j
    exact Finset.sum_congr rfl fun j _ => by rw [hf]
  calc ∑ i : S, ‖(sect R S *ᵥ x) i‖ ^ 2 = ∑ i : S, ‖(R a) i‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ => by rw [h1]
    _ = ∑ i ∈ S, ‖(R a) i‖ ^ 2 := Finset.sum_coe_sort S (fun i => ‖(R a) i‖ ^ 2)
    _ ≤ ‖R a‖ ^ 2 := sum_sq_le_norm_sq (R a) S
    _ ≤ ‖a‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hR a) 2
    _ = ∑ i ∈ S, ‖f i‖ ^ 2 := ha
    _ = ∑ i : S, ‖f i‖ ^ 2 := (Finset.sum_coe_sort S (fun i => ‖f i‖ ^ 2)).symm
    _ = ∑ i : S, ‖x i‖ ^ 2 := Finset.sum_congr rfl fun i _ => by rw [hf]

private lemma row_le {R : Amp ι →ₗ[ℂ] Amp ι} (hR : IsContraction R) (i : ι) (S : Finset ι) :
    ∑ k ∈ S, ‖entry R i k‖ ^ 2 ≤ 1 := by
  obtain ⟨a, ha, haR⟩ := exists_fin (fun k => (starRingEnd ℂ) (entry R i k)) S
  have ha' : ‖a‖ ^ 2 = ∑ k ∈ S, ‖entry R i k‖ ^ 2 :=
    ha.trans (Finset.sum_congr rfl fun k _ => by
      change ‖(starRingEnd ℂ) (entry R i k)‖ ^ 2 = _
      rw [Complex.norm_conj])
  have h2 : (R a) i = ((∑ k ∈ S, ‖entry R i k‖ ^ 2 : ℝ) : ℂ) := by
    rw [haR, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change entry R i k * (starRingEnd ℂ) (entry R i k) = _
    rw [Complex.mul_conj', Complex.ofReal_pow]
  have h3 : ‖(R a) i‖ ≤ ‖a‖ := (norm_coord_le (R a) i).trans (hR a)
  have hs : 0 ≤ ∑ k ∈ S, ‖entry R i k‖ ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  rw [h2, Complex.norm_real, Real.norm_of_nonneg hs] at h3
  have h4 := pow_le_pow_left₀ hs h3 2
  rw [ha'] at h4
  by_contra hc
  have hc' := not_le.1 hc
  nlinarith [mul_pos (sub_pos.2 hc') (sub_pos.2 hc')]

/-- The diagonal operator with the bounded entries `p`. -/
theorem exists_diagOp (p : ι → ℂ) (hp : ∀ j, ‖p j‖ ≤ 1) :
    ∃ D : Amp ι →ₗ[ℂ] Amp ι, IsContraction D ∧ ∀ a j, D a j = p j * a j := by
  have hle : ∀ (a : Amp ι) (j : ι), ‖p j * a j‖ ≤ ‖a j‖ := fun a j => by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hp j)
  have hm : ∀ a : Amp ι, Memℓp (E := fun _ : ι => ℂ) (fun j => p j * a j) 2 := fun a =>
    Memℓp.mono' (E := fun _ : ι => ℂ) (F := fun _ : ι => ℂ) (lp.memℓp a) (hle a)
  let D : Amp ι →ₗ[ℂ] Amp ι :=
    { toFun := fun a => ⟨((fun j => p j * a j) : ι → ℂ), hm a⟩
      map_add' := fun a b => lp.ext (funext fun j => mul_add (p j) (a j) (b j))
      map_smul' := fun c a => lp.ext (funext fun j => mul_left_comm (p j) c (a j)) }
  have hD : ∀ (a : Amp ι) (j : ι), D a j = p j * a j := fun _ _ => rfl
  refine ⟨D, fun a => ?_, hD⟩
  refine lp.norm_mono (E := fun _ : ι => ℂ) (F := fun _ : ι => ℂ) (p := 2) (by simp) fun j => ?_
  exact hle a j

theorem IsContraction.comp {R₁ R₂ : Amp ι →ₗ[ℂ] Amp ι} (h₁ : IsContraction R₁) (h₂ : IsContraction R₂) :
    IsContraction (R₁ ∘ₗ R₂) := fun a => (h₁ _).trans (h₂ a)

theorem sect_contraction [DecidableEq ι] {R : Amp ι →ₗ[ℂ] Amp ι} (hR : IsContraction R) (S : Finset ι) :
    (1 - sect R S * (sect R S)ᴴ).PosSemidef := by
  exact posSemidef_flip _ (posSemidef_one_sub _ (sect_sum_le hR S))

/-- The rows and columns of a contraction are square summable. -/
theorem summable_entry_mul {R₁ R₂ : Amp ι →ₗ[ℂ] Amp ι} (h₁ : IsContraction R₁) (h₂ : IsContraction R₂) (i j : ι) :
    Summable fun k => ‖entry R₁ i k‖ * ‖entry R₂ k j‖ := by
  obtain ⟨e, he⟩ := exists_basis j
  have hc : Summable fun k => ‖entry R₂ k j‖ ^ 2 := by
    have e1 : (fun k => ‖entry R₂ k j‖ ^ 2) = fun k => ‖(R₂ e) k‖ ^ 2 :=
      funext fun k => by rw [he]
    rw [e1]
    exact summable_sq (R₂ e)
  have hr : Summable fun k => ‖entry R₁ i k‖ ^ 2 :=
    summable_of_sum_le (fun k => sq_nonneg _) (row_le h₁ i)
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun k => ?_) (hr.add hc)
  have h3 : ‖entry R₁ i k‖ * ‖entry R₂ k j‖ ≤ ‖entry R₁ i k‖ ^ 2 + ‖entry R₂ k j‖ ^ 2 := by
    nlinarith [sq_nonneg (‖entry R₁ i k‖ - ‖entry R₂ k j‖), sq_nonneg ‖entry R₁ i k‖,
      sq_nonneg ‖entry R₂ k j‖]
  exact h3

theorem entry_comp_diag {R₁ R₂ D : Amp ι →ₗ[ℂ] Amp ι} (h₁ : IsContraction R₁) (p : ι → ℂ)
    (hD : ∀ a j, D a j = p j * a j) (i j : ι) :
    entry (R₁ ∘ₗ D ∘ₗ R₂) i j = ∑' k, entry R₁ i k * p k * entry R₂ k j := by
  obtain ⟨e, he⟩ := exists_basis j
  have h := (hasSum_apply h₁ (D (R₂ e)) i).tsum_eq
  have h0 : entry (R₁ ∘ₗ D ∘ₗ R₂) i j = (R₁ (D (R₂ e))) i := he _ i
  rw [h0, ← h]
  exact tsum_congr fun k => by rw [hD, he R₂ k, mul_assoc]

theorem norm_det_le_one {m : Type*} [Fintype m] [DecidableEq m] {W : Matrix m m ℂ}
    (hW : (1 - W * Wᴴ).PosSemidef) : ‖W.det‖ ≤ 1 := by
  have h := det_re_mono (Matrix.posSemidef_self_mul_conjTranspose W) hW
  have e : (W * Wᴴ).det = ((‖W.det‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Complex.ofReal_pow]
    exact Complex.mul_conj' W.det
  rw [e, Complex.ofReal_re, Matrix.det_one, Complex.one_re] at h
  by_contra hc
  have hc' := not_le.1 hc
  nlinarith [mul_pos (sub_pos.2 hc') (sub_pos.2 hc')]

/-- Every principal minor of the round trip is at most the product of the factors. -/
theorem norm_minor_le [DecidableEq ι] {R₁ R₂ : Amp ι →ₗ[ℂ] Amp ι} (h₁ : IsContraction R₁) (h₂ : IsContraction R₂)
    {p : ι → ℂ} (hp : ∀ j, ‖p j‖ ≤ 1) (S : Finset ι) :
    ‖(Matrix.of fun i j : S => roundTripC p R₁ R₂ i j).det‖ ≤ ∏ j ∈ S, ‖p j‖ := by
  obtain ⟨D, hDc, hD⟩ := exists_diagOp p hp
  have hT : IsContraction (R₁ ∘ₗ D ∘ₗ R₂) := h₁.comp (hDc.comp h₂)
  have hM : (Matrix.of fun i j : S => roundTripC p R₁ R₂ i j) =
      Matrix.diagonal (fun j : S => p j) * sect (R₁ ∘ₗ D ∘ₗ R₂) S := by
    ext i j
    rw [Matrix.diagonal_mul]
    change roundTripC p R₁ R₂ i j = p i * entry (R₁ ∘ₗ D ∘ₗ R₂) i j
    exact congrArg (fun z => p i * z) (entry_comp_diag h₁ p hD i j).symm
  have h1 : ‖(sect (R₁ ∘ₗ D ∘ₗ R₂) S).det‖ ≤ 1 := norm_det_le_one (sect_contraction hT S)
  rw [hM, Matrix.det_mul, Matrix.det_diagonal, norm_mul, norm_prod,
    Finset.prod_coe_sort S (fun j => ‖p j‖)]
  exact mul_le_of_le_one_right (Finset.prod_nonneg fun j _ => norm_nonneg _) h1

end CasimirCeiling
