import Mathlib

def wishpool_target_prop : Prop :=
  let triangle (baseLength offset : ℝ) : Set ℂ :=
    interior (convexHull ℝ ({0, Complex.mk 0 baseLength,
      Complex.mk (-2 / baseLength) offset} : Set ℂ))
  let contentSquared (degree : ℕ) (baseLength offset : ℝ) : ℝ :=
    sInf (Set.range fun coefficients : Fin (degree + 1) → ℂ =>
      MeasureTheory.integral
        ((MeasureTheory.volume : MeasureTheory.Measure ℂ).restrict (triangle baseLength offset))
        (fun z : ℂ =>
          ‖star z - Finset.univ.sum (fun j : Fin (degree + 1) =>
            coefficients j * z ^ j.val)‖ ^ 2))
  ∀ (degree : ℕ) (baseLength : ℝ), 0 < degree → 0 < baseLength →
    ∃ offsets : List ℝ, offsets ≠ [] ∧
      ∀ offset : ℝ, offset ∈ offsets ↔
        ∀ otherOffset : ℝ,
          contentSquared degree baseLength otherOffset ≤ contentSquared degree baseLength offset
