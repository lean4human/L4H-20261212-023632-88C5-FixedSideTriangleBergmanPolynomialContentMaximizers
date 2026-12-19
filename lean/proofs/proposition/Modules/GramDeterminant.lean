import GramLeastSquares

open Matrix
open scoped InnerProductSpace ComplexOrder

namespace TriangleContent

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [Fintype ι] [DecidableEq ι]

theorem gram_det (v : ι → E) (f : E) (hv : LinearIndependent ℂ v) :
    (Matrix.gram ℂ (Sum.elim v (fun _ : Unit => f))).det =
      (Matrix.gram ℂ v).det * (‖f - gramFit v f‖ ^ 2 : ℝ) := by
  let G := Matrix.gram ℂ v
  let B : Matrix ι Unit ℂ := fun i _ => ⟪v i,f⟫_ℂ
  let C : Matrix Unit ι ℂ := fun _ i => ⟪f,v i⟫_ℂ
  let D : Matrix Unit Unit ℂ := fun _ _ => ⟪f,f⟫_ℂ
  have hG : IsUnit G.det :=
    isUnit_iff_ne_zero.mpr ((det_gram_ne_zero_iff_linearIndependent (𝕜 := ℂ)).mpr hv)
  let : Invertible G := ((Matrix.isUnit_iff_isUnit_det G).mpr hG).invertible
  have haug : Matrix.gram ℂ (Sum.elim v (fun _ : Unit => f)) = Matrix.fromBlocks G B C D := by
    ext i j
    cases i <;> cases j <;> rfl
  have hfit (i : ι) : (G⁻¹ * B) i () = gramCoeffs v f i := rfl
  rw [haug, Matrix.det_fromBlocks₁₁, invOf_eq_nonsing_inv,
    Matrix.det_unique (D - C * G⁻¹ * B)]
  congr 1
  rw [Matrix.sub_apply, Matrix.mul_assoc, Matrix.mul_apply]
  simp only [hfit]
  have hinner : (∑ j, C () j * gramCoeffs v f j) = ⟪f, gramFit v f⟫_ℂ := by
    simp [C,gramFit,inner_sum,inner_smul_right,mul_comm]
  rw [hinner]
  change ⟪f,f⟫_ℂ - ⟪f,gramFit v f⟫_ℂ = _
  rw [← inner_sub_right]
  have hz : ⟪gramFit v f,f - gramFit v f⟫_ℂ = 0 := by
    conv_lhs => lhs; unfold gramFit
    simp [sum_inner, inner_smul_left, gram_normal v f hv]
  have he : ⟪f, f - gramFit v f⟫_ℂ = ⟪f - gramFit v f,f - gramFit v f⟫_ℂ := by
    rw [inner_sub_left,hz,sub_zero]
  rw [he, inner_self_eq_norm_sq_to_K]
  change ((‖f - gramFit v f‖ : ℝ) : ℂ) ^ 2 = (↑(‖f - gramFit v f‖ ^ 2) : ℂ)
  exact (Complex.ofReal_pow _ _).symm

theorem gram_det_ratio (v : ι → E) (f : E) (hv : LinearIndependent ℂ v) :
    sInf (Set.range fun c : ι → ℂ => ‖f - ∑ i, c i • v i‖^2) =
      (Matrix.gram ℂ (Sum.elim v (fun _ : Unit => f))).det.re /
        (Matrix.gram ℂ v).det.re := by
  rw [gram_inf v f hv,gram_det v f hv,Complex.mul_re]
  have hpos : 0 < (Matrix.gram ℂ v).det :=
    ((Matrix.posDef_gram_iff_linearIndependent (𝕜 := ℂ)).mpr hv).det_pos
  have hreal := Complex.pos_iff.mp hpos
  change ‖f - gramFit v f‖ ^ 2 = _
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  field_simp [hreal.1.ne']

end TriangleContent
