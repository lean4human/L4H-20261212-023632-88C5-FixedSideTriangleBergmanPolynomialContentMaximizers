import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Abel

open Matrix Complex
open scoped InnerProductSpace ComplexOrder

namespace TriangleContent

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [Fintype ι] [DecidableEq ι]

noncomputable def gramCoeffs (v : ι → E) (f : E) : ι → ℂ :=
  (gram ℂ v)⁻¹ *ᵥ (fun i => ⟪v i, f⟫_ℂ)

noncomputable def gramFit (v : ι → E) (f : E) : E :=
  ∑ i, gramCoeffs v f i • v i

theorem gram_normal (v : ι → E) (f : E) (hv : LinearIndependent ℂ v) (i : ι) :
    ⟪v i, f - gramFit v f⟫_ℂ = 0 := by
  have hdet : IsUnit (gram ℂ v).det :=
    isUnit_iff_ne_zero.mpr ((det_gram_ne_zero_iff_linearIndependent (𝕜 := ℂ)).mpr hv)
  have h : (gram ℂ v) *ᵥ gramCoeffs v f = (fun i => ⟪v i, f⟫_ℂ) := by
    unfold gramCoeffs
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]
  rw [inner_sub_right, sub_eq_zero]
  calc
    _ = ((gram ℂ v) *ᵥ gramCoeffs v f) i := (congrFun h i).symm
    _ = _ := by
      unfold gramFit
      simp [mulVec, dotProduct, inner_sum, inner_smul_right, mul_comm]

theorem gram_pythagoras (v : ι → E) (f : E) (hv : LinearIndependent ℂ v) (c : ι → ℂ) :
    ‖f - ∑ i, c i • v i‖^2 =
      ‖f - gramFit v f‖^2 + ‖gramFit v f - ∑ i, c i • v i‖^2 := by
  let r := f - gramFit v f
  have horth (i : ι) : ⟪r,v i⟫_ℂ = 0 := by
    rw [← inner_conj_symm, gram_normal v f hv i, map_zero]
  have hsum (a : ι → ℂ) : ⟪r,∑ i, a i • v i⟫_ℂ = 0 := by
    simp [inner_sum,inner_smul_right,horth]
  have hfit : ⟪r,gramFit v f - ∑ i, c i • v i⟫_ℂ = 0 := by
    rw [inner_sub_right]
    unfold gramFit
    rw [hsum,hsum,sub_self]
  have he : f - ∑ i, c i • v i = r + (gramFit v f - ∑ i, c i • v i) := by
    dsimp [r]
    abel
  rw [he]
  simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hfit

omit [DecidableEq ι] in
theorem gramFit_mem_span (v : ι → E) (c : ι → ℂ) :
    (∑ i, c i • v i) ∈ Submodule.span ℂ (Set.range v) :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

theorem gram_inf (v : ι → E) (f : E) (hv : LinearIndependent ℂ v) :
    sInf (Set.range fun c : ι → ℂ => ‖f - ∑ i, c i • v i‖^2) =
      ‖f - gramFit v f‖^2 := by
  apply le_antisymm
  · exact csInf_le ⟨0,by rintro _ ⟨c,rfl⟩; positivity⟩ ⟨gramCoeffs v f,rfl⟩
  · apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨c,rfl⟩
    change _ ≤ ‖f - ∑ i, c i • v i‖^2
    rw [gram_pythagoras v f hv c]
    exact le_add_of_nonneg_right (sq_nonneg _)

theorem gram_residual_pos (v : ι → E) (f : E) (hf : f ∉ Submodule.span ℂ (Set.range v)) :
    0 < ‖f - gramFit v f‖^2 := by
  have h : f - gramFit v f ≠ 0 := fun he => hf (sub_eq_zero.mp he ▸ gramFit_mem_span v (gramCoeffs v f))
  exact sq_pos_of_pos (norm_pos_iff.mpr h)

end TriangleContent
