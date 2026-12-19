import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Algebra.Polynomial.Roots

open Set Polynomial

namespace TriangleContent

noncomputable def ratio (P D : ℝ[X]) (x : ℝ) := P.eval x / D.eval x

noncomputable def stationary (P D : ℝ[X]) : ℝ[X] := P.derivative * D - P * D.derivative

theorem ratio_deriv (P D : ℝ[X]) (x : ℝ) (hD : D.eval x ≠ 0) :
    HasDerivAt (ratio P D) ((stationary P D).eval x / (D.eval x)^2) x := by
  unfold ratio stationary
  rw [eval_sub,eval_mul,eval_mul]
  exact (P.hasDerivAt x).fun_div (D.hasDerivAt x) hD

theorem stationary_list (P D : ℝ[X]) (hD : ∀ x, 0 < D.eval x)
    (h₀ : 0 < ratio P D 0) (R : ℝ) (hR : 0 < R)
    (htail : ∀ x, R ≤ |x| → ratio P D x ≤ ratio P D 0 / 2) :
    ∃ offsets : List ℝ, offsets ≠ [] ∧
      ∀ x, x ∈ offsets ↔
        (stationary P D).eval x = 0 ∧
          ∀ y, (stationary P D).eval y = 0 →
            P.eval y * D.eval x ≤ P.eval x * D.eval y := by
  classical
  let f := ratio P D
  have hder (x : ℝ) := ratio_deriv P D x (hD x).ne'
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hder x).continuousAt
  have hzero : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith, hR.le⟩
  obtain ⟨a,ha,hamax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,hzero⟩ hc.continuousOn
  have hmax (x : ℝ) : f x ≤ f a := by
    by_cases hx : x ∈ Icc (-R) R
    · exact hamax hx
    · have hr : R ≤ |x| := by
        rw [mem_Icc,← abs_le] at hx
        exact (lt_of_not_ge hx).le
      exact (htail x hr).trans ((show f 0 / 2 ≤ f 0 by linarith [h₀]).trans (hamax hzero))
  have hstat (x : ℝ) (hx : ∀ y, f y ≤ f x) : (stationary P D).eval x=0 := by
    have hl : IsLocalMax f x := Filter.Eventually.of_forall hx
    have hz := hl.deriv_eq_zero
    rw [(hder x).deriv] at hz
    exact (div_eq_zero_iff.mp hz).resolve_right (pow_ne_zero _ (hD x).ne')
  have hW : stationary P D ≠ 0 := by
    intro hw
    obtain ⟨z,hz,hzder⟩ := exists_deriv_eq_slope f hR hc.continuousOn
      (fun x _ => (hder x).differentiableAt.differentiableWithinAt)
    rw [(hder z).deriv,hw,eval_zero,zero_div] at hzder
    have hre : f R = f 0 := by
      have hd := (div_eq_zero_iff.mp hzder.symm).resolve_right (by simpa using hR.ne')
      linarith
    have ht := htail R (by rw [abs_of_pos hR])
    change f R ≤ f 0/2 at ht
    linarith
  have hroot : ∀ x : ℝ, x ∈ (stationary P D).rootSet ℝ ↔ (stationary P D).eval x = 0 := by
    intro x
    simpa [Polynomial.IsRoot] using (Polynomial.mem_rootSet_of_ne (S := ℝ) (a := x) hW)
  let roots := ((stationary P D).rootSet_finite ℝ).toFinset
  let winners := roots.filter fun x => ∀ y ∈ roots,
    P.eval y * D.eval x ≤ P.eval x * D.eval y
  have hmem (x : ℝ) : x ∈ winners ↔
      (stationary P D).eval x = 0 ∧
        ∀ y, (stationary P D).eval y = 0 →
          P.eval y * D.eval x ≤ P.eval x * D.eval y := by
    simp only [winners,Finset.mem_filter,roots,Set.Finite.mem_toFinset,hroot]
  have ham : a ∈ winners := by
    apply (hmem a).2
    exact ⟨hstat a hmax,fun y _ => (div_le_div_iff₀ (hD y) (hD a)).mp (hmax y)⟩
  refine ⟨winners.toList,?_,?_⟩
  · intro he
    have ha' : a ∈ winners.toList := Finset.mem_toList.mpr ham
    simp [he] at ha'
  · intro x
    exact Finset.mem_toList.trans (hmem x)

theorem global_max_list (P D : ℝ[X]) (hD : ∀ x, 0 < D.eval x)
    (h₀ : 0 < ratio P D 0) (R : ℝ) (hR : 0 < R)
    (htail : ∀ x, R ≤ |x| → ratio P D x ≤ ratio P D 0 / 2) :
    ∃ offsets : List ℝ, offsets ≠ [] ∧
      ∀ x, x ∈ offsets ↔ ∀ y, ratio P D y ≤ ratio P D x := by
  obtain ⟨offsets,hn,hm⟩ := stationary_list P D hD h₀ R hR htail
  let f := ratio P D
  have hder (x : ℝ) := ratio_deriv P D x (hD x).ne'
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hder x).continuousAt
  have hzero : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith, hR.le⟩
  obtain ⟨a,ha,hamax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,hzero⟩ hc.continuousOn
  have hmax (x : ℝ) : f x ≤ f a := by
    by_cases hx : x ∈ Icc (-R) R
    · exact hamax hx
    · have hr : R ≤ |x| := by
        rw [mem_Icc,← abs_le] at hx
        exact (lt_of_not_ge hx).le
      exact (htail x hr).trans ((show f 0 / 2 ≤ f 0 by linarith [h₀]).trans (hamax hzero))
  have hstat (x : ℝ) (hx : ∀ y, f y ≤ f x) : (stationary P D).eval x=0 := by
    have hl : IsLocalMax f x := Filter.Eventually.of_forall hx
    have hz := hl.deriv_eq_zero
    rw [(hder x).deriv] at hz
    exact (div_eq_zero_iff.mp hz).resolve_right (pow_ne_zero _ (hD x).ne')
  refine ⟨offsets,hn,fun x => ?_⟩
  rw [hm]
  constructor
  · rintro ⟨_,hx⟩ y
    exact (hmax y).trans ((div_le_div_iff₀ (hD a) (hD x)).mpr (hx a (hstat a hmax)))
  · intro hx
    exact ⟨hstat x hx,fun y _ => (div_le_div_iff₀ (hD y) (hD x)).mp (hx y)⟩

end TriangleContent
