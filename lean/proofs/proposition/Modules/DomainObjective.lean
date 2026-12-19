import DomainL2
import GramDeterminant
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory Set
open scoped InnerProductSpace ComplexOrder ENNReal

namespace TriangleContent

noncomputable section

variable {U : Set ℂ}

private theorem domain_monomial_ae (hU : IsOpen U) (hb : Bornology.IsBounded U) (n : ℕ) :
    ⇑(domainMonomial hU hb n) =ᵐ[domainMeasure U] (fun z => z ^ n) :=
  MemLp.coeFn_toLp _

private theorem domain_conj_ae (hU : IsOpen U) (hb : Bornology.IsBounded U) :
    ⇑(domainConj hU hb) =ᵐ[domainMeasure U] (fun z => star z) :=
  MemLp.coeFn_toLp _

private theorem domain_inner_ae {f g : DomainL2 U} {F G : ℂ → ℂ}
    (hf : ⇑f =ᵐ[domainMeasure U] F) (hg : ⇑g =ᵐ[domainMeasure U] G) :
    ⟪f,g⟫_ℂ = ∫ z, star (F z) * G z ∂domainMeasure U := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf,hg] with z hz hw
  simp [RCLike.inner_apply, hz, hw, mul_comm]

def domainObjective (U : Set ℂ) (degree : ℕ) : ℝ :=
  sInf (Set.range fun c : Fin (degree + 1) → ℂ =>
    ∫ z, ‖star z - evalCoeff c z‖ ^ 2 ∂domainMeasure U)

theorem domain_residual_norm (hU : IsOpen U) (hb : Bornology.IsBounded U) {degree : ℕ}
    (c : Fin (degree + 1) → ℂ) :
    ‖domainConj hU hb - ∑ i, c i • domainMonomial hU hb i.val‖ ^ 2 =
      ∫ z, ‖star z - evalCoeff c z‖ ^ 2 ∂domainMeasure U := by
  let r := domainConj hU hb - ∑ i, c i • domainMonomial hU hb i.val
  have hAE : ⇑r =ᵐ[domainMeasure U] (fun z => star z - evalCoeff c z) :=
    (Lp.coeFn_sub _ _).trans
      ((MemLp.coeFn_toLp (continuous_memLp hU hb Complex.continuous_conj)).sub (domain_sum_ae hU hb c))
  change ‖r‖ ^ 2 = _
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) r, domain_inner_ae hAE hAE]
  have he (z : ℂ) : star (star z - evalCoeff c z) * (star z - evalCoeff c z) =
      (↑(‖star z - evalCoeff c z‖ ^ 2) : ℂ) := by
    simpa only [Complex.normSq_eq_norm_sq, starRingEnd_apply] using
      (Complex.normSq_eq_conj_mul_self (z := star z - evalCoeff c z)).symm
  simp_rw [he]
  rw [integral_complex_ofReal]
  rfl

theorem domain_objective_le (U : Set ℂ) {degree : ℕ} (c : Fin (degree + 1) → ℂ) :
    domainObjective U degree ≤ ∫ z, ‖star z - evalCoeff c z‖ ^ 2 ∂domainMeasure U := by
  unfold domainObjective
  refine csInf_le ⟨0, ?_⟩ (Set.mem_range_self c)
  rintro x ⟨d,rfl⟩
  exact integral_nonneg fun _ => sq_nonneg _

def domainMoment (U : Set ℂ) (p q : ℕ) : ℂ :=
  ∫ z, z ^ p * (star z) ^ q ∂domainMeasure U

def momentGram {ι : Type*} (d : ι → ℕ) (M : ℕ → ℕ → ℂ) : Matrix ι ι ℂ :=
  fun i j => M (d j) (d i)

def momentAugGram {ι : Type*} (d : ι → ℕ) (M : ℕ → ℕ → ℂ) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ :=
  Matrix.fromBlocks (momentGram d M) (fun i _ => M 0 (d i + 1))
    (fun _ j => M (d j + 1) 0) (fun _ _ => M 1 1)

theorem domain_moment_gram (hU : IsOpen U) (hb : Bornology.IsBounded U) {ι : Type*}
    (d : ι → ℕ) :
    Matrix.gram ℂ (fun i => domainMonomial hU hb (d i)) = momentGram d (domainMoment U) := by
  ext i j
  change ⟪domainMonomial hU hb (d i),domainMonomial hU hb (d j)⟫_ℂ = _
  rw [domain_inner_ae (domain_monomial_ae hU hb (d i)) (domain_monomial_ae hU hb (d j))]
  simp [momentGram, domainMoment, star_pow, mul_comm]

theorem domain_moment_aug_gram (hU : IsOpen U) (hb : Bornology.IsBounded U) {ι : Type*}
    (d : ι → ℕ) :
    Matrix.gram ℂ (Sum.elim (fun i => domainMonomial hU hb (d i))
      (fun _ : Unit => domainConj hU hb)) = momentAugGram d (domainMoment U) := by
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j => exact congrFun (congrFun (domain_moment_gram hU hb d) i) j
    | inr j =>
      change ⟪domainMonomial hU hb (d i),domainConj hU hb⟫_ℂ = domainMoment U 0 (d i + 1)
      rw [domain_inner_ae (domain_monomial_ae hU hb (d i)) (domain_conj_ae hU hb)]
      simp [domainMoment, star_pow, pow_succ]
  | inr i =>
    cases j with
    | inl j =>
      change ⟪domainConj hU hb,domainMonomial hU hb (d j)⟫_ℂ = domainMoment U (d j + 1) 0
      rw [domain_inner_ae (domain_conj_ae hU hb) (domain_monomial_ae hU hb (d j))]
      simp [domainMoment, pow_succ, mul_comm]
    | inr j =>
      change ⟪domainConj hU hb,domainConj hU hb⟫_ℂ = domainMoment U 1 1
      rw [domain_inner_ae (domain_conj_ae hU hb) (domain_conj_ae hU hb)]
      simp [domainMoment]

theorem domain_objective_ratio (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hne : U.Nonempty) (degree : ℕ) :
    domainObjective U degree =
      (momentAugGram (fun i : Fin (degree + 1) => i.val) (domainMoment U)).det.re /
        (momentGram (fun i : Fin (degree + 1) => i.val) (domainMoment U)).det.re := by
  simpa only [domainObjective, domain_residual_norm hU hb, domain_moment_gram hU hb,
    domain_moment_aug_gram hU hb] using gram_det_ratio
      (fun i : Fin (degree + 1) => domainMonomial hU hb i.val) (domainConj hU hb)
      (domain_monomial_independent hU hb hne degree)

theorem domain_det_pos (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hne : U.Nonempty) (degree : ℕ) :
    0 < (momentGram (fun i : Fin (degree + 1) => i.val) (domainMoment U)).det.re := by
  rw [← domain_moment_gram hU hb]
  exact (Complex.pos_iff.mp ((Matrix.posDef_gram_iff_linearIndependent (𝕜 := ℂ)).mpr
    (domain_monomial_independent hU hb hne degree)).det_pos).1

theorem domain_objective_pos (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hne : U.Nonempty) (degree : ℕ) : 0 < domainObjective U degree := by
  have he := gram_inf (fun i : Fin (degree + 1) => domainMonomial hU hb i.val)
    (domainConj hU hb) (domain_monomial_independent hU hb hne degree)
  simp only [domain_residual_norm hU hb] at he
  rw [domainObjective, he]
  exact gram_residual_pos _ _ (domain_conj_not_mem_span hU hb hne degree)

end

end TriangleContent
