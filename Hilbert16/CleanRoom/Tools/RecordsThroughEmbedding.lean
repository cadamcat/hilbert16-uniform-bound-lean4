import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.RetainedInputsInverse
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.RecordsAcrossAdded
/-! # Inverse records read through an embedding of the coordinates

Let the derivative of a square, after an injective linear map of the
coordinates of a second square, be the derivative of the second square
followed by a linear map of its physical block, the exogenous block kept; and
let the derivative of the records after that map be a linear map of the
records of the second square plus a term in its physical block. Where the
first derivative is invertible, so is the second, and the inverse records of
the first in the exogenous directions are those of the second, mapped: an
exogenous direction moves neither physical block.
Source: `05-elimination.tex:84–98,352–383,495–526,943–968`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination ContinuousLinearMap

/-- The exogenous directions of a square. -/
def exogenousInclusion (N e : ℕ) : Space e →L[ℝ] Space (N + e) :=
  (appendCoordinates N e).toContinuousLinearEquiv.toContinuousLinearMap ∘L inr ℝ (Space N) (Space e)

theorem exogenousInclusion_apply {N e : ℕ} (ξ : Space e) :
    exogenousInclusion N e ξ = Fin.append (0 : Space N) ξ := rfl

theorem sourceBlock_exogenousInclusion {N e : ℕ} (ξ : Space e) :
    sourceBlock (exogenousInclusion N e ξ) = 0 := by
  funext i
  simp [exogenousInclusion_apply, sourceBlock]

theorem unknownBlock_exogenousInclusion {N e : ℕ} (ξ : Space e) :
    unknownBlock (exogenousInclusion N e ξ) = ξ := by
  funext i
  simp [exogenousInclusion_apply, unknownBlock]

/-- Inverse records through an embedding of the coordinates. -/
theorem inverse_records_through {N N' e r r' : ℕ}
    (dσ : Space (N + e) →L[ℝ] Space (N + e)) (dσ' : Space (N' + e) →L[ℝ] Space (N' + e))
    (dout : Space (N + e) →L[ℝ] Space r) (dout' : Space (N' + e) →L[ℝ] Space r')
    (emb : Space (N' + e) →L[ℝ] Space (N + e)) (Λ : Space N' →L[ℝ] Space N)
    (Ψ : Space N' →L[ℝ] Space r) (P : Space r' →L[ℝ] Space r)
    (inv : dσ.IsInvertible) (injE : Function.Injective emb)
    (sq : ∀ v, dσ (emb v) = Fin.append (Λ (sourceBlock (dσ' v))) (unknownBlock (dσ' v)))
    (out : ∀ v, dout (emb v) = P (dout' v) + Ψ (sourceBlock (dσ' v))) :
    dσ'.IsInvertible ∧
      dout ∘L (dσ.inverse ∘L exogenousInclusion N e) =
        P ∘L (dout' ∘L (dσ'.inverse ∘L exogenousInclusion N' e)) := by
  obtain ⟨Eσ, hEσ⟩ := inv
  have injσ : Function.Injective dσ := by
    rw [← hEσ]
    exact Eσ.injective
  have inj : Function.Injective dσ' := by
    intro v w h
    apply injE
    apply injσ
    rw [sq, sq, h]
  have injL : Function.Injective dσ'.toLinearMap := inj
  have surj : Function.Surjective dσ'.toLinearMap := LinearMap.injective_iff_surjective.mp injL
  let A := ContinuousLinearEquiv.ofBijective dσ' (LinearMap.ker_eq_bot.mpr injL)
    (LinearMap.range_eq_top.mpr surj)
  have hA : (A : Space (N' + e) →L[ℝ] Space (N' + e)) = dσ' :=
    ContinuousLinearEquiv.coe_ofBijective _ _ _
  refine ⟨⟨A, hA⟩, ?_⟩
  ext1 ξ
  have right : dσ' (dσ'.inverse (exogenousInclusion N' e ξ)) = exogenousInclusion N' e ξ := by
    rw [← hA, ContinuousLinearMap.inverse_equiv]
    exact A.apply_symm_apply _
  have key : emb (dσ'.inverse (exogenousInclusion N' e ξ)) = dσ.inverse (exogenousInclusion N e ξ) := by
    apply injσ
    rw [sq, right, sourceBlock_exogenousInclusion, unknownBlock_exogenousInclusion, map_zero,
      ← hEσ, ContinuousLinearMap.inverse_equiv]
    change Fin.append (0 : Space N) ξ = Eσ (Eσ.symm (exogenousInclusion N e ξ))
    rw [Eσ.apply_symm_apply]
    rfl
  change dout (dσ.inverse (exogenousInclusion N e ξ)) =
    P (dout' (dσ'.inverse (exogenousInclusion N' e ξ)))
  rw [← key, out, right, sourceBlock_exogenousInclusion, map_zero, add_zero]

/-- The norm form: the inverse records of the first square are at most those of
the second times the norm of the map of the records. -/
theorem inverse_records_through_norm {N N' e r r' : ℕ}
    (dσ : Space (N + e) →L[ℝ] Space (N + e)) (dσ' : Space (N' + e) →L[ℝ] Space (N' + e))
    (dout : Space (N + e) →L[ℝ] Space r) (dout' : Space (N' + e) →L[ℝ] Space r')
    (emb : Space (N' + e) →L[ℝ] Space (N + e)) (Λ : Space N' →L[ℝ] Space N)
    (Ψ : Space N' →L[ℝ] Space r) (P : Space r' →L[ℝ] Space r)
    (inv : dσ.IsInvertible) (injE : Function.Injective emb)
    (sq : ∀ v, dσ (emb v) = Fin.append (Λ (sourceBlock (dσ' v))) (unknownBlock (dσ' v)))
    (out : ∀ v, dout (emb v) = P (dout' v) + Ψ (sourceBlock (dσ' v))) :
    dσ'.IsInvertible ∧
      ‖dout ∘L (dσ.inverse ∘L exogenousInclusion N e)‖ ≤
        ‖P‖ * ‖dout' ∘L (dσ'.inverse ∘L exogenousInclusion N' e)‖ := by
  obtain ⟨i, eq⟩ := inverse_records_through dσ dσ' dout dout' emb Λ Ψ P inv injE sq out
  exact ⟨i, eq ▸ opNorm_comp_le _ _⟩

#print axioms exogenousInclusion_apply
#print axioms sourceBlock_exogenousInclusion
#print axioms unknownBlock_exogenousInclusion
#print axioms inverse_records_through
#print axioms inverse_records_through_norm

end Hilbert16.CleanRoom
