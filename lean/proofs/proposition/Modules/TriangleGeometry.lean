import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory Set
open scoped Matrix ENNReal

namespace TriangleContent

noncomputable section

abbrev RefPlane := Fin 2 → ℝ

private def coord₀ : RefPlane →L[ℝ] ℝ := ContinuousLinearMap.proj 0
private def coord₁ : RefPlane →L[ℝ] ℝ := ContinuousLinearMap.proj 1

def referenceClosed : Set RefPlane :=
  (coord₀ ⁻¹' Ici 0 ∩ coord₁ ⁻¹' Ici 0) ∩ (coord₀ + coord₁) ⁻¹' Iic 1

def referenceOpen : Set RefPlane :=
  (coord₀ ⁻¹' Ioi 0 ∩ coord₁ ⁻¹' Ioi 0) ∩ (coord₀ + coord₁) ⁻¹' Iio 1

theorem mem_referenceOpen (v : RefPlane) :
    v ∈ referenceOpen ↔ 0 < v 0 ∧ 0 < v 1 ∧ v 0 + v 1 < 1 := by
  change ((0 < v 0 ∧ 0 < v 1) ∧ v 0 + v 1 < 1) ↔ _
  exact and_assoc

private theorem reference_interior : interior referenceClosed = referenceOpen := by
  have surj₀ : Function.Surjective coord₀ := fun x => ⟨![x, 0], rfl⟩
  have surj₁ : Function.Surjective coord₁ := fun x => ⟨![0, x], rfl⟩
  have surjSum : Function.Surjective (coord₀ + coord₁) := by
    intro x
    refine ⟨![x, 0], ?_⟩
    change x + 0 = x
    exact add_zero x
  unfold referenceClosed referenceOpen
  rw [interior_inter, interior_inter,
    ← (coord₀.isOpenMap surj₀).preimage_interior_eq_interior_preimage coord₀.continuous,
    ← (coord₁.isOpenMap surj₁).preimage_interior_eq_interior_preimage coord₁.continuous,
    ← ((coord₀ + coord₁).isOpenMap surjSum).preimage_interior_eq_interior_preimage
      (coord₀ + coord₁).continuous, interior_Ici, interior_Iic]

theorem referenceOpen_isOpen : IsOpen referenceOpen := reference_interior ▸ isOpen_interior

private theorem reference_hull :
    convexHull ℝ ({0, ![1, 0], ![0, 1]} : Set RefPlane) = referenceClosed := by
  apply Subset.antisymm
  · apply convexHull_min
    · intro v hv
      simp only [mem_insert_iff, mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl <;>
        norm_num [referenceClosed, coord₀, coord₁]
    · exact ((convex_Ici _).is_linear_preimage coord₀.toLinearMap.isLinear).inter
        ((convex_Ici _).is_linear_preimage coord₁.toLinearMap.isLinear) |>.inter
          ((convex_Iic _).is_linear_preimage (coord₀ + coord₁).toLinearMap.isLinear)
  · intro v hv
    change (0 ≤ v 0 ∧ 0 ≤ v 1) ∧ v 0 + v 1 ≤ 1 at hv
    let w : Fin 3 → ℝ := ![1 - v 0 - v 1, v 0, v 1]
    let z : Fin 3 → RefPlane := ![0, ![1, 0], ![0, 1]]
    have hw₀ (i : Fin 3) (_ : i ∈ Finset.univ) : 0 ≤ w i := by
      fin_cases i <;> simp [w] <;> linarith [hv.1.1, hv.1.2, hv.2]
    have hw₁ : ∑ i, w i = 1 := by simp [Fin.sum_univ_three, w]; ring
    have hz (i : Fin 3) (_ : i ∈ Finset.univ) :
        z i ∈ ({0, ![1, 0], ![0, 1]} : Set RefPlane) := by
      fin_cases i <;> simp [z]
    have h := Finset.univ.centerMass_mem_convexHull hw₀ (hw₁.symm ▸ zero_lt_one) hz
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw₁] at h
    convert h using 1
    funext i
    fin_cases i <;> simp [Fin.sum_univ_three, w, z]

def fixedTriangle (a x : ℝ) : Set ℂ :=
  interior (convexHull ℝ ({0, Complex.mk 0 a, Complex.mk (-2 / a) x} : Set ℂ))

private def triangleMatrix (a x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, -2 / a; a, x]

private theorem triangleMatrix_det {a x : ℝ} (ha : a ≠ 0) :
    (triangleMatrix a x).det = 2 := by
  rw [triangleMatrix, Matrix.det_fin_two]
  simp
  field_simp

private def triangleLinearEquiv {a : ℝ} (ha : a ≠ 0) (x : ℝ) : RefPlane ≃ₗ[ℝ] ℂ :=
  let h : IsUnit (triangleMatrix a x).det := by
    rw [triangleMatrix_det ha]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  ((triangleMatrix a x).toLinearEquiv' (Matrix.invertibleOfIsUnitDet _ h)).trans
    Complex.basisOneI.equivFun.symm

def triangleMap {a : ℝ} (ha : a ≠ 0) (x : ℝ) : RefPlane ≃L[ℝ] ℂ :=
  (triangleLinearEquiv ha x).toContinuousLinearEquiv

theorem triangleMap_apply {a : ℝ} (ha : a ≠ 0) (x : ℝ) (v : RefPlane) :
    triangleMap ha x v = (v 0 : ℂ) * Complex.mk 0 a +
      (v 1 : ℂ) * Complex.mk (-2 / a) x := by
  change Complex.measurableEquivPi.symm ((triangleMatrix a x).toLin' v) = _
  apply Complex.ext <;>
    simp [triangleMatrix, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] <;> ring

theorem fixedTriangle_eq_image {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    fixedTriangle a x = triangleMap ha x '' referenceOpen := by
  rw [← reference_interior]
  change _ = (triangleMap ha x).toHomeomorph '' interior referenceClosed
  rw [(triangleMap ha x).toHomeomorph.image_interior, ← reference_hull]
  unfold fixedTriangle
  congr 1
  change _ = (triangleMap ha x).toLinearMap '' _
  rw [LinearMap.image_convexHull]
  congr 1
  simp [image_insert_eq, triangleMap_apply]

theorem fixedTriangle_isOpen (a x : ℝ) : IsOpen (fixedTriangle a x) := isOpen_interior

theorem fixedTriangle_nonempty {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    (fixedTriangle a x).Nonempty := by
  rw [fixedTriangle_eq_image ha]
  exact (show referenceOpen.Nonempty from
    ⟨![(1 / 4 : ℝ), 1 / 4], (mem_referenceOpen _).2 (by norm_num)⟩).image _

theorem fixedTriangle_coords {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    ∀ z ∈ fixedTriangle a x, ∃ s t : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
      z = (s : ℂ) * Complex.mk 0 a + (t : ℂ) * Complex.mk (-2 / a) x := by
  rw [fixedTriangle_eq_image ha]
  rintro z ⟨v, hv, rfl⟩
  obtain ⟨hs, ht, hsum⟩ := (mem_referenceOpen _).1 hv
  exact ⟨v 0, v 1, hs.le, by linarith, triangleMap_apply ha x v⟩

theorem referenceOpen_subset_cube : referenceOpen ⊆ Icc (0 : RefPlane) 1 := by
  intro v hv
  obtain ⟨hs, ht, hsum⟩ := (mem_referenceOpen v).1 hv
  constructor
  · intro i
    fin_cases i
    · exact hs.le
    · exact ht.le
  · intro i
    fin_cases i
    · change v 0 ≤ 1
      linarith
    · change v 1 ≤ 1
      linarith

theorem fixedTriangle_bounded {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    Bornology.IsBounded (fixedTriangle a x) := by
  rw [fixedTriangle_eq_image ha]
  exact ((isCompact_Icc (a := (0 : RefPlane)) (b := 1)).image
    (triangleMap ha x).continuous).isBounded.subset (image_mono referenceOpen_subset_cube)

private theorem triangleMap_volume {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    Measure.map (triangleMap ha x) volume = (2⁻¹ : ℝ≥0∞) • volume := by
  change Measure.map (Complex.measurableEquivPi.symm ∘ (triangleMatrix a x).toLin') volume = _
  have hm : (triangleMatrix a x).det ≠ 0 := by rw [triangleMatrix_det ha]; norm_num
  rw [← Measure.map_map Complex.measurableEquivPi.symm.measurable
      (Matrix.toLin' (triangleMatrix a x)).continuous_of_finiteDimensional.measurable,
    Real.map_matrix_volume_pi_eq_smul_volume_pi hm,
    Measure.map_smul _ (Complex.measurableEquivPi.symm.measurable.aemeasurable),
    Complex.volume_preserving_equiv_pi.symm.map_eq, triangleMatrix_det ha]
  rw [abs_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹),
    ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (2 : ℝ))]
  norm_num

theorem triangleMap_restrict {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    Measure.map (triangleMap ha x) (volume.restrict referenceOpen) =
      (2⁻¹ : ℝ≥0∞) • volume.restrict (fixedTriangle a x) := by
  let e := (triangleMap ha x).toHomeomorph.toMeasurableEquiv
  change Measure.map e (volume.restrict referenceOpen) = _
  have he : e ⁻¹' fixedTriangle a x = referenceOpen := by
    rw [fixedTriangle_eq_image ha]
    change e ⁻¹' (e '' referenceOpen) = _
    exact preimage_image_eq _ e.injective
  rw [← he, ← e.restrict_map]
  change (Measure.map (triangleMap ha x) volume).restrict _ = _
  rw [triangleMap_volume, Measure.restrict_smul]

theorem fixedTriangle_volume_le {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    volume (fixedTriangle a x) ≤ 2 := by
  let e := (triangleMap ha x).toHomeomorph.toMeasurableEquiv
  have H := congrArg (fun m : Measure ℂ => m univ) (triangleMap_restrict ha x)
  change (Measure.map e (volume.restrict referenceOpen)) univ = _ at H
  rw [Measure.map_apply e.measurable MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ, Measure.smul_apply, Measure.restrict_apply_univ,
    smul_eq_mul] at H
  have hcube : volume referenceOpen ≤ 1 := by
    apply (measure_mono referenceOpen_subset_cube).trans
    rw [Real.volume_Icc_pi]
    simp
  have htwo : (2 : ℝ≥0∞) * 2⁻¹ = 1 := by
    exact ENNReal.mul_inv_cancel (by norm_num) (by simp)
  calc
    volume (fixedTriangle a x) = 2 * volume referenceOpen := by
      rw [H, ← mul_assoc, htwo, one_mul]
    _ ≤ 2 * 1 := mul_le_mul_right hcube _
    _ = 2 := mul_one _

end

end TriangleContent
