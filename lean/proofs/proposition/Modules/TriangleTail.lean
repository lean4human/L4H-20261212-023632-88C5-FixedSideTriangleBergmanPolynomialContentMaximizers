import DomainObjective

open MeasureTheory Set
open scoped ENNReal

namespace TriangleContent

private theorem linear_evalCoeff {degree : ℕ} (hdegree : 0 < degree) (k z : ℂ) :
    evalCoeff (degree := degree) (fun i => if i.val = 1 then k else 0) z = k * z := by
  let j : Fin (degree + 1) := ⟨1, by omega⟩
  unfold evalCoeff
  rw [Finset.sum_eq_single j]
  · simp [j]
  · intro i _ hij
    have h : i.val ≠ 1 := fun hi => hij (Fin.ext hi)
    simp [h]
  · simp

private theorem residual_bound (a x s t : ℝ) (ha : 0 < a) (hs : 0 ≤ s) (hs₁ : s ≤ 1) :
    let b : ℂ := Complex.mk 0 a
    let w : ℂ := Complex.mk (-2 / a) x
    let z : ℂ := (s : ℂ) * b + (t : ℂ) * w
    ‖star z - (star w / w) * z‖ ^ 2 ≤ 16 / ((-2 / a)^2 + x^2) := by
  dsimp only
  let b : ℂ := Complex.mk 0 a
  let w : ℂ := Complex.mk (-2 / a) x
  let z : ℂ := (s : ℂ) * b + (t : ℂ) * w
  let e := star z - (star w / w) * z
  change ‖e‖ ^ 2 ≤ _
  have hw : w ≠ 0 := by
    intro he
    have he' := congrArg Complex.re he
    change -2 / a = 0 at he'
    have hneg : -2 / a < 0 := div_neg_of_neg_of_pos (by norm_num) ha
    exact hneg.ne he'
  have he : w * e = (4 * s : ℝ) * Complex.I := by
    have hm : w * (star w / w) = star w := by field_simp
    dsimp only [e]
    rw [mul_sub, ← mul_assoc, hm]
    apply Complex.ext <;>
      simp [z, w, b, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.sub_re, Complex.sub_im] <;> field_simp [ha.ne'] <;> ring
  have hn := congrArg (fun y : ℂ => ‖y‖ ^ 2) he
  change ‖w * e‖ ^ 2 = ‖((4 * s : ℝ) : ℂ) * Complex.I‖ ^ 2 at hn
  rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow] at hn
  have hw' : ‖w‖ ^ 2 = (-2 / a)^2 + x^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change (-2 / a) * (-2 / a) + x * x = _
    ring
  rw [hw'] at hn
  apply (le_div_iff₀ (hw' ▸ sq_pos_of_pos (norm_pos_iff.mpr hw))).mpr
  rw [mul_comm, hn]
  nlinarith [sq_nonneg (1 - s),mul_nonneg hs (sub_nonneg.mpr hs₁)]

theorem triangle_objective_bound {U : Set ℂ} {degree : ℕ} {a x : ℝ}
    (hdegree : 0 < degree) (ha : 0 < a) (hOpen : IsOpen U) (hBounded : Bornology.IsBounded U)
    (hArea : (volume : Measure ℂ) U ≤ 2)
    (hCoords : ∀ z ∈ U, ∃ s t : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
      z = (s : ℂ) * Complex.mk 0 a + (t : ℂ) * Complex.mk (-2 / a) x) :
    domainObjective U degree ≤ 32 / ((-2 / a)^2 + x^2) := by
  let w := Complex.mk (-2 / a) x
  let c : Fin (degree + 1) → ℂ := fun i => if i.val = 1 then star w / w else 0
  have hfinite : (volume : Measure ℂ) U ≠ ∞ := ne_top_of_le_ne_top (by norm_num) hArea
  have : IsFiniteMeasure (domainMeasure U) := isFiniteMeasure_restrict.mpr hfinite
  have hcont : Continuous (fun z => star z - evalCoeff c z) :=
    Complex.continuous_conj.sub (continuous_evalCoeff c)
  have hint' : Integrable (fun z => ‖star z - evalCoeff c z‖ ^ 2) (domainMeasure U) := by
    exact MemLp.integrable_norm_pow (p := 2) (continuous_memLp hOpen hBounded hcont) (by norm_num)
  refine (domain_objective_le U c).trans ?_
  let K : ℝ := 16 / ((-2 / a)^2 + x^2)
  have hle : ∀ᵐ z ∂domainMeasure U, ‖star z - evalCoeff c z‖ ^ 2 ≤ K := by
    filter_upwards [ae_restrict_mem hOpen.measurableSet] with z hz
    obtain ⟨s,t,hs,hs₁,rfl⟩ := hCoords z hz
    rw [linear_evalCoeff hdegree]
    exact residual_bound a x s t ha hs hs₁
  calc
    _ ≤ ∫ _ : ℂ, K ∂domainMeasure U := integral_mono_ae hint' (integrable_const K) hle
    _ ≤ 2 * K := by
      rw [integral_const, smul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by dsimp only [K]; positivity)
      rw [measureReal_def, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      exact_mod_cast ENNReal.toReal_mono (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hArea
    _ = _ := by unfold K; ring

theorem triangle_tail_from_bound (U : ℝ → Set ℂ) (degree : ℕ) {a : ℝ}
    (h₀ : 0 < domainObjective (U 0) degree)
    (hbound : ∀ x, domainObjective (U x) degree ≤ 32 / ((-2 / a)^2 + x^2)) :
    ∃ R : ℝ, 0 < R ∧ ∀ x, R ≤ |x| →
      domainObjective (U x) degree ≤ domainObjective (U 0) degree / 2 := by
  let d := domainObjective (U 0) degree
  let R := 1 + 64 / d
  use R
  constructor
  · positivity
  · intro x hx
    have h₁ : 1 ≤ |x| := (le_add_of_nonneg_right (by positivity : 0 ≤ 64 / d)).trans hx
    have h₂ : 64 / d ≤ |x| := (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)).trans hx
    have h₃ : |x| ≤ x^2 := by
      nlinarith [abs_nonneg x, sq_abs x, mul_nonneg (abs_nonneg x) (sub_nonneg.mpr h₁)]
    have h₄ := (div_le_iff₀ h₀).mp (h₂.trans h₃)
    refine (hbound x).trans ?_
    apply (div_le_iff₀ (by nlinarith [sq_abs x, sq_nonneg (-2 / a)])).mpr
    have h₅ := mul_nonneg (le_of_lt h₀) (sq_nonneg (-2 / a))
    change 32 ≤ d / 2 * ((-2 / a)^2 + x^2)
    nlinarith

end TriangleContent
