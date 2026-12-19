import DomainMax
import TriangleTail
import TriangleGeometry

open MeasureTheory Set Polynomial
open scoped ENNReal

namespace TriangleContent

theorem fixedTriangle_max_list (degree : ℕ) (a : ℝ) (hdegree : 0 < degree) (ha : 0 < a)
    (M : ℕ → ℕ → ℂ[X])
    (hBounded : ∀ x, Bornology.IsBounded (fixedTriangle a x))
    (hArea : ∀ x, (volume : Measure ℂ) (fixedTriangle a x) ≤ 2)
    (hMoment : ∀ (x : ℝ) p q, (M p q).eval (x : ℂ) = domainMoment (fixedTriangle a x) p q) :
    ∃ offsets : List ℝ, offsets ≠ [] ∧
      ∀ x, x ∈ offsets ↔
        ∀ y, domainObjective (fixedTriangle a y) degree ≤ domainObjective (fixedTriangle a x) degree := by
  have h₀ := domain_objective_pos (fixedTriangle_isOpen a 0) (hBounded 0)
    (fixedTriangle_nonempty ha.ne' 0) degree
  have hbound x := triangle_objective_bound hdegree ha (fixedTriangle_isOpen a x) (hBounded x)
    (hArea x) (fixedTriangle_coords ha.ne' x)
  obtain ⟨R,hR,hTail⟩ := triangle_tail_from_bound (fixedTriangle a) degree h₀ hbound
  exact domain_max_list (fixedTriangle a) degree M (fixedTriangle_isOpen a) hBounded
    (fixedTriangle_nonempty ha.ne') hMoment R hR hTail

end TriangleContent
