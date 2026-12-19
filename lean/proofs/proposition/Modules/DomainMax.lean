import DomainObjective
import Stationary
import Mathlib.Algebra.Polynomial.Eval.Degree

open MeasureTheory Polynomial Set

namespace TriangleContent

noncomputable section

def polynomialRe (P : ℂ[X]) : ℝ[X] :=
  P.sum fun n c => Polynomial.monomial n c.re

theorem polynomialRe_eval (P : ℂ[X]) (x : ℝ) :
    (polynomialRe P).eval x = (P.eval (x : ℂ)).re := by
  rw [polynomialRe, Polynomial.eval_eq_sum (p := P)]
  simp only [Polynomial.sum, Polynomial.eval_finsetSum, Polynomial.eval_monomial, Complex.re_sum, Complex.mul_re,
    ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

def gramPolynomial {ι : Type*} (d : ι → ℕ) (M : ℕ → ℕ → ℂ[X]) : Matrix ι ι ℂ[X] :=
  fun i j => M (d j) (d i)

def augmentedGramPolynomial {ι : Type*} (d : ι → ℕ) (M : ℕ → ℕ → ℂ[X]) :
    Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ[X] :=
  Matrix.fromBlocks (gramPolynomial d M) (fun i _ => M 0 (d i + 1))
    (fun _ j => M (d j + 1) 0) (fun _ _ => M 1 1)

theorem gramPolynomial_eval {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℕ)
    (M : ℕ → ℕ → ℂ[X]) (x : ℝ) :
    (polynomialRe (gramPolynomial d M).det).eval x =
      (momentGram d (fun p q => (M p q).eval (x : ℂ))).det.re := by
  rw [polynomialRe_eval]
  change ((Polynomial.evalRingHom (x : ℂ)) (gramPolynomial d M).det).re = _
  rw [RingHom.map_det]
  rfl

theorem augmentedGramPolynomial_eval {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℕ)
    (M : ℕ → ℕ → ℂ[X]) (x : ℝ) :
    (polynomialRe (augmentedGramPolynomial d M).det).eval x =
      (momentAugGram d (fun p q => (M p q).eval (x : ℂ))).det.re := by
  rw [polynomialRe_eval]
  change ((Polynomial.evalRingHom (x : ℂ)) (augmentedGramPolynomial d M).det).re = _
  rw [RingHom.map_det]
  congr 2 with i j
  cases i <;> cases j <;> rfl

theorem domain_max_list (U : ℝ → Set ℂ) (degree : ℕ) (M : ℕ → ℕ → ℂ[X])
    (hOpen : ∀ x, IsOpen (U x)) (hBounded : ∀ x, Bornology.IsBounded (U x))
    (hNonempty : ∀ x, (U x).Nonempty)
    (hMoment : ∀ (x : ℝ) p q, (M p q).eval (x : ℂ) = domainMoment (U x) p q)
    (R : ℝ) (hR : 0 < R)
    (hTail : ∀ x, R ≤ |x| → domainObjective (U x) degree ≤ domainObjective (U 0) degree / 2) :
    ∃ offsets : List ℝ, offsets ≠ [] ∧
      ∀ x, x ∈ offsets ↔ ∀ y, domainObjective (U y) degree ≤ domainObjective (U x) degree := by
  let d : Fin (degree + 1) → ℕ := Fin.val
  let P := polynomialRe (augmentedGramPolynomial d M).det
  let D := polynomialRe (gramPolynomial d M).det
  have hD (x : ℝ) : 0 < D.eval x := by
    dsimp [D]
    rw [gramPolynomial_eval]
    simpa only [hMoment, d] using domain_det_pos (hOpen x) (hBounded x) (hNonempty x) degree
  have he (x : ℝ) : ratio P D x = domainObjective (U x) degree := by
    unfold ratio P D
    rw [gramPolynomial_eval, augmentedGramPolynomial_eval,
      domain_objective_ratio (hOpen x) (hBounded x) (hNonempty x)]
    simp only [hMoment, d]
  obtain ⟨offsets,hn,hm⟩ := global_max_list P D hD
    (he 0 ▸ domain_objective_pos (hOpen 0) (hBounded 0) (hNonempty 0) degree)
    R hR (fun x hx => by simpa only [he] using hTail x hx)
  exact ⟨offsets,hn,by simpa only [he] using hm⟩

end

end TriangleContent
