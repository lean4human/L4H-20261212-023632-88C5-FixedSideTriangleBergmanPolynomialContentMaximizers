import GramLeastSquares
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Algebra.Polynomial.Roots

open MeasureTheory Filter Set
open scoped InnerProductSpace ComplexOrder ENNReal Topology Polynomial

namespace TriangleContent

noncomputable section

abbrev domainMeasure (U : Set ℂ) : Measure ℂ := volume.restrict U
abbrev DomainL2 (U : Set ℂ) := Lp ℂ 2 (domainMeasure U)

variable {U : Set ℂ}

theorem continuous_memLp (hU : IsOpen U) (hb : Bornology.IsBounded U)
    {f : ℂ → ℂ} (hf : Continuous f) : MemLp f 2 (domainMeasure U) := by
  have hc : IsCompact (closure U) := hb.isCompact_closure
  have : IsFiniteMeasure (domainMeasure U) := isFiniteMeasure_restrict.mpr
    ((measure_mono subset_closure).trans_lt hc.measure_lt_top).ne
  obtain ⟨M,hM⟩ := (hc.image hf.norm).bddAbove
  refine MemLp.of_bound hf.aestronglyMeasurable M ?_
  filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
  exact hM ⟨x,subset_closure hx,rfl⟩

def domainMonomial (hU : IsOpen U) (hb : Bornology.IsBounded U) (n : ℕ) : DomainL2 U :=
  (continuous_memLp hU hb (continuous_id.pow n)).toLp (fun z => z^n)

def domainConj (hU : IsOpen U) (hb : Bornology.IsBounded U) : DomainL2 U :=
  (continuous_memLp hU hb Complex.continuous_conj).toLp (fun z => star z)

def evalCoeff {degree : ℕ} (c : Fin (degree + 1) → ℂ) (z : ℂ) : ℂ :=
  ∑ i, c i * z ^ i.val

theorem continuous_evalCoeff {degree : ℕ} (c : Fin (degree + 1) → ℂ) :
    Continuous (evalCoeff c) := by
  unfold evalCoeff
  fun_prop

theorem domain_sum_ae (hU : IsOpen U) (hb : Bornology.IsBounded U) {degree : ℕ}
    (c : Fin (degree + 1) → ℂ) :
    ⇑(∑ i, c i • domainMonomial hU hb i.val) =ᵐ[domainMeasure U] evalCoeff c := by
  apply (Lp.coeFn_finsetSum _ _).trans
  have h (i : Fin (degree + 1)) :
      ⇑(c i • domainMonomial hU hb i.val) =ᵐ[domainMeasure U]
        (fun z : ℂ => c i * z ^ i.val) :=
    (Lp.coeFn_smul _ _).trans ((MemLp.coeFn_toLp _).mono fun _ hz => congrArg (c i * ·) hz)
  have hs := eventuallyEq_sum (s := Finset.univ) fun i _ => h i
  apply hs.trans
  exact EventuallyEq.of_eq (funext fun z => Finset.sum_apply z _ _)

theorem domain_monomial_independent (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hne : U.Nonempty) (degree : ℕ) :
    LinearIndependent ℂ (fun i : Fin (degree + 1) => domainMonomial hU hb i.val) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hsum i
  have hAE := (domain_sum_ae hU hb c).symm.trans (hsum ▸ Lp.coeFn_zero ℂ 2 (domainMeasure U))
  have hzero := (volume : Measure ℂ).eqOn_open_of_ae_eq hAE hU
    (continuous_evalCoeff c).continuousOn continuous_zero.continuousOn
  let P : ℂ[X] := ∑ j : Fin (degree + 1), Polynomial.monomial j.val (c j)
  have hP : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    obtain ⟨z,hz⟩ := hne
    refine (infinite_of_mem_nhds z (hU.mem_nhds hz)).mono fun x hx => ?_
    change P.eval x = 0
    simpa [P, Polynomial.eval_finsetSum, evalCoeff] using hzero hx
  have hi := congrArg (fun p : ℂ[X] => p.coeff i.val) hP
  simpa [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Fin.val_inj, eq_comm] using hi

theorem not_complex_differentiable_conj (z : ℂ) : ¬ DifferentiableAt ℂ (fun w : ℂ => star w) z := by
  intro h
  have h₁ := (h.hasFDerivAt.restrictScalars ℝ).unique
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt
  have ha : fderiv ℂ (fun w : ℂ => star w) z 1 = 1 := by
    simpa using DFunLike.congr_fun h₁ (1 : ℂ)
  have hb : fderiv ℂ (fun w : ℂ => star w) z Complex.I = -Complex.I := by
    simpa using DFunLike.congr_fun h₁ Complex.I
  have hh := (fderiv ℂ (fun w : ℂ => star w) z).map_smul Complex.I (1 : ℂ)
  rw [smul_eq_mul, mul_one, hb, ha, smul_eq_mul, mul_one] at hh
  exact Complex.I_ne_zero (by linear_combination (-(1 / 2 : ℂ)) * hh)

theorem domain_conj_not_mem_span (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hne : U.Nonempty) (degree : ℕ) :
    domainConj hU hb ∉ Submodule.span ℂ (Set.range
      (fun i : Fin (degree + 1) => domainMonomial hU hb i.val)) := by
  intro hm
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hm
  have hAE := (MemLp.coeFn_toLp (continuous_memLp hU hb Complex.continuous_conj)).symm.trans
    (hc ▸ domain_sum_ae hU hb c)
  have hEq := (volume : Measure ℂ).eqOn_open_of_ae_eq hAE hU Complex.continuous_conj.continuousOn
    (continuous_evalCoeff c).continuousOn
  obtain ⟨z,hz⟩ := hne
  have hdiff : DifferentiableAt ℂ (evalCoeff c) z := by
    unfold evalCoeff
    fun_prop
  exact not_complex_differentiable_conj z (hdiff.congr_of_eventuallyEq
    (Filter.eventuallyEq_iff_exists_mem.mpr ⟨U,hU.mem_nhds hz,fun _ hx => hEq hx⟩))

end

end TriangleContent
