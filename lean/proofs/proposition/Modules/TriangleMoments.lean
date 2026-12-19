import TriangleGeometry
import DomainObjective
import Mathlib.Data.Nat.Choose.Sum

open MeasureTheory Set Finset
open scoped Polynomial ENNReal

namespace TriangleContent

noncomputable section

private def refMonomial (m n : ℕ) (v : RefPlane) : ℂ :=
  (v 0 : ℂ) ^ m * (v 1 : ℂ) ^ n

private def refMoment (m n : ℕ) : ℂ :=
  ∫ v in referenceOpen, refMonomial m n v

private def vertexPolynomial (a : ℝ) : ℂ[X] :=
  Polynomial.C (Complex.mk (-2 / a) 0) + Polynomial.C Complex.I * Polynomial.X

private def conjugateVertexPolynomial (a : ℝ) : ℂ[X] :=
  Polynomial.C (Complex.mk (-2 / a) 0) - Polynomial.C Complex.I * Polynomial.X

private theorem vertexPolynomial_eval (a x : ℝ) :
    (vertexPolynomial a).eval (x : ℂ) = Complex.mk (-2 / a) x := by
  apply Complex.ext <;> simp [vertexPolynomial, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im]

private theorem conjugateVertexPolynomial_eval (a x : ℝ) :
    (conjugateVertexPolynomial a).eval (x : ℂ) = star (Complex.mk (-2 / a) x) := by
  apply Complex.ext <;> simp [conjugateVertexPolynomial, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im]

private def momentCoefficient (a x : ℝ) (p q i j : ℕ) : ℂ :=
  let b := Complex.mk 0 a
  let w := Complex.mk (-2 / a) x
  (p.choose i : ℂ) * (q.choose j : ℂ) *
    b ^ i * w ^ (p - i) * (star b) ^ j * (star w) ^ (q - j)

private def momentCoefficientPolynomial (a : ℝ) (p q i j : ℕ) : ℂ[X] :=
  let b := Complex.mk 0 a
  Polynomial.C (p.choose i : ℂ) * Polynomial.C (q.choose j : ℂ) *
    Polynomial.C (b ^ i) * vertexPolynomial a ^ (p - i) *
    Polynomial.C ((star b) ^ j) * conjugateVertexPolynomial a ^ (q - j)

def triangleMomentPolynomial (a : ℝ) (p q : ℕ) : ℂ[X] :=
  Polynomial.C 2 * ∑ ij ∈ (range (p + 1) ×ˢ range (q + 1)),
    momentCoefficientPolynomial a p q ij.1 ij.2 *
      Polynomial.C (refMoment (ij.1 + ij.2) (p - ij.1 + (q - ij.2)))

private theorem refMonomial_integrable (m n : ℕ) :
    IntegrableOn (refMonomial m n) referenceOpen := by
  apply IntegrableOn.mono_set _ referenceOpen_subset_cube
  have hf : Continuous (refMonomial m n) := by
    unfold refMonomial
    fun_prop
  exact hf.continuousOn.integrableOn_compact isCompact_Icc

private theorem product_expand {a : ℝ} (ha : a ≠ 0) (x : ℝ) (p q : ℕ) (v : RefPlane) :
    triangleMap ha x v ^ p * (star (triangleMap ha x v)) ^ q =
      ∑ ij ∈ (range (p + 1) ×ˢ range (q + 1)),
        momentCoefficient a x p q ij.1 ij.2 *
          refMonomial (ij.1 + ij.2) (p - ij.1 + (q - ij.2)) v := by
  rw [triangleMap_apply ha]
  have hstar (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
  simp only [star_add, star_mul, hstar, add_pow, sum_mul_sum, sum_product,
    momentCoefficient, refMonomial]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  simp only [mul_pow, pow_add]
  ring

private theorem weighted_reference_integral (a x : ℝ) (p q : ℕ) :
    (∫ v in referenceOpen,
      ∑ ij ∈ (range (p + 1) ×ˢ range (q + 1)),
        momentCoefficient a x p q ij.1 ij.2 *
          refMonomial (ij.1 + ij.2) (p - ij.1 + (q - ij.2)) v) =
      ∑ ij ∈ (range (p + 1) ×ˢ range (q + 1)),
        momentCoefficient a x p q ij.1 ij.2 *
          refMoment (ij.1 + ij.2) (p - ij.1 + (q - ij.2)) := by
  rw [integral_finsetSum]
  · simp only [refMoment, integral_const_mul]
  · intro ij hij
    exact (refMonomial_integrable _ _).const_mul _

theorem triangleMomentPolynomial_eval {a : ℝ} (ha : a ≠ 0) (x : ℝ) (p q : ℕ) :
    (triangleMomentPolynomial a p q).eval (x : ℂ) = domainMoment (fixedTriangle a x) p q := by
  let e := (triangleMap ha x).toHomeomorph.toMeasurableEquiv
  let f : ℂ → ℂ := fun z => z ^ p * (star z) ^ q
  have he := integral_map_equiv (μ := volume.restrict referenceOpen) e f
  change (∫ z, f z ∂Measure.map (triangleMap ha x) (volume.restrict referenceOpen)) =
    (∫ v in referenceOpen, f (triangleMap ha x v)) at he
  rw [triangleMap_restrict ha, integral_smul_measure] at he
  change _ = ∫ z in fixedTriangle a x, f z
  have hscale : ((2⁻¹ : ℝ≥0∞).toReal) = (2 : ℝ)⁻¹ := by norm_num
  rw [hscale, Complex.real_smul] at he
  push_cast at he
  calc
    _ = 2 * ∑ ij ∈ (range (p + 1) ×ˢ range (q + 1)),
        momentCoefficient a x p q ij.1 ij.2 *
          refMoment (ij.1 + ij.2) (p - ij.1 + (q - ij.2)) := by
      simp only [triangleMomentPolynomial, momentCoefficientPolynomial, momentCoefficient,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum, Polynomial.eval_pow,
        vertexPolynomial_eval, conjugateVertexPolynomial_eval]
    _ = 2 * (∫ v in referenceOpen, f (triangleMap ha x v)) := by
      rw [← weighted_reference_integral]
      simp_rw [f, product_expand ha]
    _ = _ := by
      rw [← he, ← mul_assoc]
      norm_num

end

end TriangleContent
