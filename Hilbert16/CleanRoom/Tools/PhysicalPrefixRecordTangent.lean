import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.RetainedInputsInverse
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.PhysicalPrefixJacobian
/-! # Record inverse tangents through a completed physical prefix

The physical prefix depends only on the physical block. Its
Jacobian is the identity on the exogenous directions. The full
composed square and the suffix square therefore have the same
inverse-record derivatives in those directions, at every admitted
point where both square derivatives are invertible. Source:
`05-elimination.tex:943–968`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination ContinuousLinearMap
open scoped Topology

variable {n e r : ℕ}

/-- The diagonal physical change has the identity derivative in
every exogenous direction, at an arbitrary admitted source point. -/
theorem physical_prefix_exogenous {physical : Space n → Space n} {z : Space (n+e)}
    (smooth : DifferentiableAt ℝ physical (sourceBlock z)) :
    let H := fun x : Space (n+e) => Fin.append (physical (sourceBlock x)) (unknownBlock x)
    let ι := (appendCoordinates n e).toContinuousLinearEquiv.toContinuousLinearMap ∘L inr ℝ (Space n) (Space e)
    DifferentiableAt ℝ H z ∧ ∀ v, fderiv ℝ H z (ι v) = ι v := by
  let D := fderiv ℝ physical (sourceBlock z)
  let src := coordinateSelector (𝕜 := ℝ) (Fin.castAdd e : Fin n → Fin (n+e))
  let unk := coordinateSelector (𝕜 := ℝ) (Fin.natAdd n : Fin e → Fin (n+e))
  let pack := (appendCoordinates n e).toContinuousLinearEquiv.toContinuousLinearMap
  have pair := (smooth.hasFDerivAt.comp z src.hasFDerivAt).prodMk unk.hasFDerivAt
  have hder : HasFDerivAt (fun x : Space (n+e) => Fin.append (physical (sourceBlock x)) (unknownBlock x))
      (pack ∘L ((D ∘L src).prod unk)) z :=
    pack.hasFDerivAt.comp z pair
  refine ⟨hder.differentiableAt,fun v => ?_⟩
  rw [hder.fderiv]
  change Fin.append (D (src (Fin.append (0 : Space n) v)))
    (unk (Fin.append (0 : Space n) v)) = Fin.append (0 : Space n) v
  have empty : src (Fin.append (0 : Space n) v) = 0 := funext fun j => Fin.append_left _ _ j
  have kept : unk (Fin.append (0 : Space n) v) = v := funext fun j => Fin.append_right _ _ j
  rw [empty,kept,map_zero]

/-- An exact locally factored square and equal record outputs have
equal inverse-record tangents through the fixed physical prefix. -/
theorem physical_prefix_record_tangent {F G : Space (n+e) → Space (n+e)}
    {o p : Space (n+e) → Space r} {physical : Space n → Space n} {z : Space (n+e)}
    (same : F =ᶠ[𝓝 z] (fun x => Fin.append (physical (sourceBlock x)) (unknownBlock x)) ∘ G)
    (records : o =ᶠ[𝓝 z] p) (gDiff : DifferentiableAt ℝ G z)
    (physDiff : DifferentiableAt ℝ physical (sourceBlock (G z)))
    (invF : (fderiv ℝ F z).IsInvertible) (invG : (fderiv ℝ G z).IsInvertible) :
    let ι := (appendCoordinates n e).toContinuousLinearEquiv.toContinuousLinearMap ∘L inr ℝ (Space n) (Space e)
    fderiv ℝ o z ∘L ((fderiv ℝ F z).inverse ∘L ι) =
      fderiv ℝ p z ∘L ((fderiv ℝ G z).inverse ∘L ι) := by
  let H := fun x : Space (n+e) => Fin.append (physical (sourceBlock x)) (unknownBlock x)
  let D := fderiv ℝ F z
  let A := fderiv ℝ H (G z)
  let B := fderiv ℝ G z
  let ι := (appendCoordinates n e).toContinuousLinearEquiv.toContinuousLinearMap ∘L inr ℝ (Space n) (Space e)
  obtain ⟨hdiff,exogenous⟩ := physical_prefix_exogenous (z := G z) physDiff
  have equal : D = A ∘L B :=
    ((hdiff.hasFDerivAt.comp z gDiff.hasFDerivAt).congr_of_eventuallyEq same).fderiv
  have invEqual (v : Space e) : D.inverse (ι v) = B.inverse (ι v) := by
    have read : D (B.inverse (ι v)) = ι v := by
      rw [equal]
      change A (B (B.inverse (ι v))) = ι v
      rw [invG.self_apply_inverse]
      exact exogenous v
    calc
      D.inverse (ι v) = D.inverse (D (B.inverse (ι v))) := congrArg D.inverse read.symm
      _ = _ := invF.inverse_apply_self _
  apply ContinuousLinearMap.ext
  intro v
  change fderiv ℝ o z (D.inverse (ι v)) = fderiv ℝ p z (B.inverse (ι v))
  rw [records.fderiv_eq,invEqual]

#print axioms physical_prefix_exogenous
#print axioms physical_prefix_record_tangent

end Hilbert16.CleanRoom
