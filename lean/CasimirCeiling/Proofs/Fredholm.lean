-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CasimirCeiling.Proofs.Sections

/-!
# The Fredholm determinant as a limit

The determinants for finitely many waves converge to the Fredholm determinant of the round trip, which is a
holomorphic function of the width of the gap.
-/

@[expose] public section

noncomputable section

open Matrix Filter Topology
open scoped ComplexOrder

namespace CasimirCeiling

variable {ι : Type*}

/-! ### Helpers on determinants -/

private theorem det_inst {m : Type*} [Fintype m] (d₁ d₂ : DecidableEq m) (A : Matrix m m ℂ) :
    @Matrix.det m d₁ _ ℂ _ A = @Matrix.det m d₂ _ ℂ _ A := by
  rw [Subsingleton.elim d₁ d₂]

private theorem det_add_eq_sum {n : Type*} [Fintype n] [DecidableEq n] (f g : n → n → ℂ) :
    (Matrix.of (f + g)).det = ∑ s : Finset n, (Matrix.of (s.piecewise f g)).det :=
  AlternatingMap.map_add_univ (Matrix.detRowAlternating (n := n) (R := ℂ)) f g

private theorem det_one_sub_eq_sum {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) :
    (1 - M).det = ∑ s : Finset n,
      (-1) ^ s.card * (M.submatrix (Subtype.val : s → n) (Subtype.val : s → n)).det := by
  have h1 : (1 - M) = Matrix.of ((-M).row + (1 : Matrix n n ℂ).row) := by
    ext i j
    change (1 : Matrix n n ℂ) i j - M i j = -(M i j) + (1 : Matrix n n ℂ) i j
    ring
  rw [h1, det_add_eq_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h2 := Matrix.det_piecewise_one_eq_submatrix_det (-M) s
  have h3 : ((-M).submatrix (Subtype.val : s → n) (Subtype.val : s → n)).det =
      (-1) ^ s.card * (M.submatrix (Subtype.val : s → n) (Subtype.val : s → n)).det := by
    have h4 : (-M).submatrix (Subtype.val : s → n) (Subtype.val : s → n) =
        -(M.submatrix (Subtype.val : s → n) (Subtype.val : s → n)) := rfl
    rw [h4, Matrix.det_neg, Fintype.card_coe]
  exact Eq.trans h2 h3

/-- The minor of a set of elements of `S` is the minor of its image in `ι`. -/
private theorem det_map_subtype [DecidableEq ι] (M : ι → ι → ℂ) (S : Finset ι) (s : Finset S) :
    ((Matrix.of fun i j : S => M i j).submatrix
        (Subtype.val : s → S) (Subtype.val : s → S)).det =
      (Matrix.of fun i j : (s.map (Function.Embedding.subtype (· ∈ S)) : Finset ι) => M i j).det := by
  let f : s → (s.map (Function.Embedding.subtype (· ∈ S)) : Finset ι) :=
    fun x => ⟨x.1.1, Finset.mem_map.2 ⟨x.1, x.2, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      have hval : (f x).1 = (f y).1 := by rw [hxy]
      apply Subtype.ext
      apply Subtype.ext
      exact hval
    · intro y
      obtain ⟨x, hx, hxy⟩ := Finset.mem_map.1 y.2
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  refine Eq.trans (congrArg Matrix.det ?_) (Matrix.det_submatrix_equiv_self (Equiv.ofBijective f hf)
    (Matrix.of fun i j : (s.map (Function.Embedding.subtype (· ∈ S)) : Finset ι) => M i j))
  ext i j
  rfl

private theorem fredholmDet_eq_tsum [DecidableEq ι] (M : ι → ι → ℂ) :
    fredholmDet M =
      ∑' S : Finset ι, (-1 : ℂ) ^ S.card * (Matrix.of fun i j : S => M i j).det := by
  unfold fredholmDet
  refine tsum_congr fun S => ?_
  refine congrArg (fun x : ℂ => (-1 : ℂ) ^ S.card * x) ?_
  exact det_inst _ _ _

private theorem tendsto_det {α n : Type*} [Fintype n] [DecidableEq n] {l : Filter α}
    {A : α → Matrix n n ℂ} {B : Matrix n n ℂ}
    (h : ∀ i j, Tendsto (fun x => A x i j) l (𝓝 (B i j))) :
    Tendsto (fun x => (A x).det) l (𝓝 B.det) := by
  simp only [Matrix.det_apply']
  exact tendsto_finsetSum _ fun σ _ =>
    (tendsto_finsetProd _ fun i _ => h (σ i) i).const_mul _

private theorem differentiableOn_det {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℂ → Matrix n n ℂ} {U : Set ℂ}
    (h : ∀ i j, DifferentiableOn ℂ (fun w => A w i j) U) :
    DifferentiableOn ℂ (fun w => (A w).det) U := by
  simp only [Matrix.det_apply']
  exact DifferentiableOn.fun_sum fun σ _ =>
    (DifferentiableOn.fun_finsetProd fun i _ => h (σ i) i).const_mul _

/-! ### Helpers on norms -/

private theorem norm_mul3_le (a q b : ℂ) (h : ‖q‖ ≤ 1) : ‖a * q * b‖ ≤ ‖a‖ * ‖b‖ := by
  rw [norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg a) h) (norm_nonneg b)

private theorem norm_sign_mul (n : ℕ) (d : ℂ) : ‖(-1 : ℂ) ^ n * d‖ = ‖d‖ := by
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

/-! ### The factors cut off outside a finite set -/

private def truncC [DecidableEq ι] (p : ι → ℂ) (F : Finset ι) (j : ι) : ℂ :=
  if j ∈ F then p j else 0

private theorem truncC_mem [DecidableEq ι] (p : ι → ℂ) {F : Finset ι} {j : ι} (h : j ∈ F) :
    truncC p F j = p j := by
  simp [truncC, h]

private theorem truncC_notMem [DecidableEq ι] (p : ι → ℂ) {F : Finset ι} {j : ι} (h : j ∉ F) :
    truncC p F j = 0 := by
  simp [truncC, h]

private theorem norm_truncC_le [DecidableEq ι] (p : ι → ℂ) (F : Finset ι) (j : ι) :
    ‖truncC p F j‖ ≤ ‖p j‖ := by
  by_cases h : j ∈ F
  · rw [truncC_mem p h]
  · rw [truncC_notMem p h, norm_zero]
    exact norm_nonneg _

private theorem tendsto_truncC [DecidableEq ι] (p : ι → ℂ) (j : ι) :
    Tendsto (fun F : Finset ι => truncC p F j) atTop (𝓝 (p j)) := by
  have h : (fun _ : Finset ι => p j) =ᶠ[atTop] fun F : Finset ι => truncC p F j := by
    filter_upwards [eventually_ge_atTop ({j} : Finset ι)] with F hF
    exact (truncC_mem p (Finset.singleton_subset_iff.1 hF)).symm
  exact Tendsto.congr' h tendsto_const_nhds

private theorem tendsto_roundTripC [DecidableEq ι] {R₁ R₂ : Amp ι →ₗ[ℂ] Amp ι} (h₁ : IsContraction R₁)
    (h₂ : IsContraction R₂) {p : ι → ℂ} (hp : ∀ j, ‖p j‖ ≤ 1) (i j : ι) :
    Tendsto (fun F : Finset ι => roundTripC (truncC p F) R₁ R₂ i j) atTop
      (𝓝 (roundTripC p R₁ R₂ i j)) := by
  have hsum : Tendsto (fun F : Finset ι => ∑' k, entry R₁ i k * truncC p F k * entry R₂ k j) atTop
      (𝓝 (∑' k, entry R₁ i k * p k * entry R₂ k j)) := by
    refine tendsto_tsum_of_dominated_convergence
      (f := fun (F : Finset ι) (k : ι) => entry R₁ i k * truncC p F k * entry R₂ k j)
      (summable_entry_mul h₁ h₂ i j) ?_ ?_
    · intro k
      exact ((tendsto_truncC p k).const_mul _).mul_const _
    · exact Eventually.of_forall fun F k =>
        norm_mul3_le _ _ _ ((norm_truncC_le p F k).trans (hp k))
  exact (tendsto_truncC p i).mul hsum

/-- The determinant for the waves of `F` as a sum over all finite sets. -/
private theorem finite_det_eq [DecidableEq ι] (R₁ R₂ : Amp ι →ₗ[ℂ] Amp ι) (p : ι → ℂ) (F : Finset ι) :
    (1 - diagonal (fun j : F => p j) * sect R₁ F *
      (diagonal (fun j : F => p j) * sect R₂ F)).det =
      ∑' A : Finset ι, (-1 : ℂ) ^ A.card *
        (Matrix.of fun i j : A => roundTripC (truncC p F) R₁ R₂ i j).det := by
  have hM : diagonal (fun j : F => p j) * sect R₁ F * (diagonal (fun j : F => p j) * sect R₂ F) =
      Matrix.of fun i j : F => roundTripC (truncC p F) R₁ R₂ i j := by
    ext i j
    have hsum : ∑' k, entry R₁ i k * truncC p F k * entry R₂ k j =
        ∑ k ∈ F, entry R₁ i k * truncC p F k * entry R₂ k j :=
      tsum_eq_sum fun k hk => by rw [truncC_notMem p hk, mul_zero, zero_mul]
    have hcoe : ∑ k ∈ F, entry R₁ i k * truncC p F k * entry R₂ k j =
        ∑ k : F, entry R₁ i k * truncC p F k * entry R₂ k j :=
      (Finset.sum_coe_sort F fun k => entry R₁ i k * truncC p F k * entry R₂ k j).symm
    have hR : roundTripC (truncC p F) R₁ R₂ i j =
        ∑ k : F, p i * (entry R₁ i k * truncC p F k * entry R₂ k j) := by
      change truncC p F i * ∑' k, entry R₁ i k * truncC p F k * entry R₂ k j = _
      rw [hsum, hcoe, truncC_mem p i.2, Finset.mul_sum]
    rw [Matrix.mul_apply]
    refine Eq.trans ?_ hR.symm
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.diagonal_mul, Matrix.diagonal_mul, truncC_mem p k.2]
    change p i * entry R₁ i k * (p k * entry R₂ k j) = p i * (entry R₁ i k * p k * entry R₂ k j)
    ring
  have hS : ∑ A ∈ F.powerset, (-1 : ℂ) ^ A.card *
        (Matrix.of fun i j : A => roundTripC (truncC p F) R₁ R₂ i j).det =
      (1 - Matrix.of fun i j : F => roundTripC (truncC p F) R₁ R₂ i j).det := by
    rw [det_one_sub_eq_sum]
    symm
    refine Finset.sum_bij (fun s _ => s.map (Function.Embedding.subtype (· ∈ F))) ?_ ?_ ?_ ?_
    · intro s _
      rw [Finset.mem_powerset]
      intro x hx
      obtain ⟨y, _, hy⟩ := Finset.mem_map.1 hx
      rw [← hy]
      exact y.2
    · intro s _ t _ h
      exact Finset.map_injective _ h
    · intro A hA
      exact ⟨A.subtype (· ∈ F), Finset.mem_univ _,
        Finset.subtype_map_of_mem fun x hx => Finset.mem_powerset.1 hA hx⟩
    · intro s _
      have hc : (s.map (Function.Embedding.subtype (· ∈ F))).card = s.card := Finset.card_map _
      have key := det_map_subtype (roundTripC (truncC p F) R₁ R₂) F s
      exact congrArg₂ (fun (n : ℕ) (x : ℂ) => (-1 : ℂ) ^ n * x) hc.symm key
  rw [hM, ← hS]
  symm
  refine tsum_eq_sum fun A hA => ?_
  obtain ⟨i, hiA, hiF⟩ := Finset.not_subset.1 fun h' => hA (Finset.mem_powerset.2 h')
  have hz : (Matrix.of fun i j : A => roundTripC (truncC p F) R₁ R₂ i j).det = 0 := by
    refine Matrix.det_eq_zero_of_row_eq_zero (⟨i, hiA⟩ : A) fun j => ?_
    change truncC p F i * ∑' k, entry R₁ i k * truncC p F k * entry R₂ k j = 0
    rw [truncC_notMem p hiF, zero_mul]
  rw [hz, mul_zero]

/-! ### The decay factors for complex widths -/

private theorem norm_cexp_le {κ r : ℝ} (hκ : 0 < κ) {w : ℂ} (hw : r < w.re) :
    ‖Complex.exp (-(κ * w))‖ ≤ Real.exp (-(κ * r)) := by
  have h : (-((κ : ℂ) * w)).re = -(κ * w.re) := by simp
  rw [Complex.norm_exp, Real.exp_le_exp, h]
  exact neg_le_neg (mul_le_mul_of_nonneg_left hw.le hκ.le)

private theorem norm_cexp_le_one {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) {w : ℂ} (hw : r < w.re) :
    ‖Complex.exp (-(κ * w))‖ ≤ 1 :=
  (norm_cexp_le hκ hw).trans (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_pos hκ hr).le))

private theorem differentiableOn_cexp (κ : ℝ) (U : Set ℂ) :
    DifferentiableOn ℂ (fun w : ℂ => Complex.exp (-(κ * w))) U := by
  have h : Differentiable ℂ (fun w : ℂ => Complex.exp (-(κ * w))) := by fun_prop
  exact h.differentiableOn

private theorem isOpen_halfPlane (r : ℝ) : IsOpen {w : ℂ | r < w.re} :=
  isOpen_lt continuous_const Complex.continuous_re

private theorem differentiableOn_roundTripC {R₁ R₂ : Amp ι →ₗ[ℂ] Amp ι} (h₁ : IsContraction R₁)
    (h₂ : IsContraction R₂) {κ : ι → ℝ} (hκ : ∀ j, 0 < κ j) {r : ℝ} (hr : 0 < r) (i j : ι) :
    DifferentiableOn ℂ (fun w : ℂ => roundTripC (fun j => Complex.exp (-(κ j * w))) R₁ R₂ i j)
      {w : ℂ | r < w.re} := by
  have hsum : DifferentiableOn ℂ
      (fun w : ℂ => ∑' k, entry R₁ i k * Complex.exp (-(κ k * w)) * entry R₂ k j)
      {w : ℂ | r < w.re} := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (F := fun (k : ι) (w : ℂ) => entry R₁ i k * Complex.exp (-(κ k * w)) * entry R₂ k j)
      (summable_entry_mul h₁ h₂ i j) ?_ (isOpen_halfPlane r) ?_
    · intro k
      exact ((differentiableOn_cexp (κ k) _).const_mul _).mul_const _
    · intro k w hw
      have hw' : r < w.re := hw
      exact norm_mul3_le _ _ _ (norm_cexp_le_one (hκ k) hr hw')
  exact (differentiableOn_cexp (κ i) _).mul hsum

/-! ### The theorems -/

/-- For finitely many waves the sum over principal minors is the usual determinant. -/
theorem sum_minors_eq_det [DecidableEq ι] (M : ι → ι → ℂ) (S : Finset ι) :
    ∑ A ∈ S.powerset, (-1) ^ A.card * (Matrix.of fun i j : A => M i j).det =
      (1 - Matrix.of fun i j : S => M i j).det := by
  rw [det_one_sub_eq_sum]
  symm
  refine Finset.sum_bij (fun s _ => s.map (Function.Embedding.subtype (· ∈ S))) ?_ ?_ ?_ ?_
  · intro s _
    rw [Finset.mem_powerset]
    intro x hx
    obtain ⟨y, _, hy⟩ := Finset.mem_map.1 hx
    rw [← hy]
    exact y.2
  · intro s _ t _ h
    exact Finset.map_injective _ h
  · intro A hA
    exact ⟨A.subtype (· ∈ S), Finset.mem_univ _,
      Finset.subtype_map_of_mem fun x hx => Finset.mem_powerset.1 hA hx⟩
  · intro s _
    have hc : (s.map (Function.Embedding.subtype (· ∈ S))).card = s.card := Finset.card_map _
    have key := det_map_subtype M S s
    exact congrArg₂ (fun (n : ℕ) (x : ℂ) => (-1 : ℂ) ^ n * x) hc.symm key

/-- For a finite set of waves `fredholmDet` is the usual determinant. -/
theorem fredholmDet_eq_det [Fintype ι] [DecidableEq ι] (M : ι → ι → ℂ) :
    fredholmDet M = (1 - Matrix.of M).det := by
  rw [fredholmDet_eq_tsum, tsum_fintype, det_one_sub_eq_sum]
  exact Finset.sum_congr rfl fun _ _ => rfl

/-- For contractions and summable factors of modulus at most 1 the determinants for finitely many waves converge to
the Fredholm determinant. -/
theorem tendsto_finite_det [DecidableEq ι] {R₁ R₂ : Amp ι →ₗ[ℂ] Amp ι} (h₁ : IsContraction R₁)
    (h₂ : IsContraction R₂) {p : ι → ℂ} (hp : ∀ j, ‖p j‖ ≤ 1) (hs : Summable fun j => ‖p j‖) :
    Tendsto (fun S : Finset ι => (1 - diagonal (fun j : S => p j) * sect R₁ S *
      (diagonal (fun j : S => p j) * sect R₂ S)).det) atTop (𝓝 (fredholmDet (roundTripC p R₁ R₂))) := by
  rw [fredholmDet_eq_tsum]
  refine Tendsto.congr (fun F => (finite_det_eq R₁ R₂ p F).symm) ?_
  refine tendsto_tsum_of_dominated_convergence
    (f := fun (F : Finset ι) (A : Finset ι) => (-1 : ℂ) ^ A.card *
      (Matrix.of fun i j : A => roundTripC (truncC p F) R₁ R₂ i j).det)
    (bound := fun A : Finset ι => ∏ j ∈ A, ‖p j‖)
    (summable_finsetProd_of_summable_nonneg (fun j => norm_nonneg (p j)) hs) ?_ ?_
  · intro A
    have hdet : Tendsto
        (fun F : Finset ι => (Matrix.of fun i j : A => roundTripC (truncC p F) R₁ R₂ i j).det) atTop
        (𝓝 (Matrix.of fun i j : A => roundTripC p R₁ R₂ i j).det) :=
      tendsto_det fun i j => tendsto_roundTripC h₁ h₂ hp i j
    exact hdet.const_mul _
  · refine Eventually.of_forall fun F A => ?_
    refine (le_of_eq (norm_sign_mul _ _)).trans ?_
    refine (norm_minor_le h₁ h₂ (fun j => (norm_truncC_le p F j).trans (hp j)) A).trans ?_
    exact Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => norm_truncC_le p F j

/-- The Fredholm determinant is a holomorphic function of the width `z` of the gap for `Re z > 0`. -/
theorem differentiableOn_fredholmDet {R₁ R₂ : Amp ι →ₗ[ℂ] Amp ι} (h₁ : IsContraction R₁)
    (h₂ : IsContraction R₂) {κ : ι → ℝ} (hκ : ∀ j, 0 < κ j)
    (hs : ∀ d : ℝ, 0 < d → Summable fun j => Real.exp (-(κ j * d))) :
    DifferentiableOn ℂ (fun z : ℂ => fredholmDet (roundTripC (fun j => Complex.exp (-(κ j * z))) R₁ R₂))
      {z | 0 < z.re} := by
  classical
  have main : ∀ r : ℝ, 0 < r → DifferentiableOn ℂ
      (fun z : ℂ => fredholmDet (roundTripC (fun j => Complex.exp (-(κ j * z))) R₁ R₂))
      {w : ℂ | r < w.re} := by
    intro r hr
    have hfun : (fun z : ℂ => fredholmDet (roundTripC (fun j => Complex.exp (-(κ j * z))) R₁ R₂)) =
        fun z : ℂ => ∑' A : Finset ι, (-1 : ℂ) ^ A.card *
          (Matrix.of fun i j : A =>
            roundTripC (fun j => Complex.exp (-(κ j * z))) R₁ R₂ i j).det :=
      funext fun z => fredholmDet_eq_tsum _
    rw [hfun]
    refine Complex.differentiableOn_tsum_of_summable_norm
      (F := fun (A : Finset ι) (z : ℂ) => (-1 : ℂ) ^ A.card *
        (Matrix.of fun i j : A => roundTripC (fun j => Complex.exp (-(κ j * z))) R₁ R₂ i j).det)
      (u := fun A : Finset ι => ∏ j ∈ A, Real.exp (-(κ j * r)))
      (summable_finsetProd_of_summable_nonneg (fun j => (Real.exp_pos _).le) (hs r hr))
      ?_ (isOpen_halfPlane r) ?_
    · intro A
      have hdet : DifferentiableOn ℂ
          (fun z : ℂ => (Matrix.of fun i j : A =>
            roundTripC (fun j => Complex.exp (-(κ j * z))) R₁ R₂ i j).det) {w : ℂ | r < w.re} :=
        differentiableOn_det fun i j => differentiableOn_roundTripC h₁ h₂ hκ hr i j
      exact hdet.const_mul _
    · intro A w hw
      have hw' : r < w.re := hw
      refine (le_of_eq (norm_sign_mul _ _)).trans ?_
      refine (norm_minor_le h₁ h₂ (p := fun j => Complex.exp (-(κ j * w)))
        (fun j => norm_cexp_le_one (hκ j) hr hw') A).trans ?_
      exact Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => norm_cexp_le (hκ j) hw'
  intro z hz
  have hz' : 0 < z.re := hz
  have hzU : z ∈ {w : ℂ | z.re / 2 < w.re} := by
    change z.re / 2 < z.re
    exact half_lt_self hz'
  exact ((main (z.re / 2) (half_pos hz')).differentiableAt
    ((isOpen_halfPlane (z.re / 2)).mem_nhds hzU)).differentiableWithinAt

end CasimirCeiling
