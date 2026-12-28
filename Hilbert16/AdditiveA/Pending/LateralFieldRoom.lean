import Hilbert16.AdditiveA.LateralParts
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-! # The original field is defined at every lateral argument -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Unfold `additiveAArguments`: it is
`Fin.append (Fin.append X (fun _ => v)) η'` with
`X i = lateralSlowProfiles G S.slow upper q R x (Fin.castAdd 1 i)` and
`η' i = x.2.2 (Fin.natAdd (S.slow.count + 1) i)`. Apply `S.larger_room X v η'`:
`‖X‖ ≤ ‖lateralSlowProfiles …‖ < S.profileRadius` by `hroom` (`pi_norm_le_iff`
on the restriction), and `‖η' - complexify S.parameterCenter‖ < parameterRadius
< S.parameterRadius` from the second conjunct of `radialProfileBox`. -/
/-- The lateral profile room and the parameter room place every lateral
argument with a state in the state disk inside the field's domain.
Source: `06-additive.tex:28–61,206–213`. -/
theorem lateral_field_room (S : AdditiveASpec) (G : AdditiveLateralGeometry)
    (profileRadius parameterRadius : ℝ) (hparameter : parameterRadius < S.parameterRadius)
    (hroom : LateralProfileRoom S G profileRadius parameterRadius) :
    LateralFieldRoom S G profileRadius parameterRadius := by
  intro upper q R x v hq hR hx hv
  have hroom_lt : ‖lateralSlowProfiles G S.slow upper q R x‖ < S.profileRadius :=
    (hroom upper q R x hq hR hx).trans_le (min_le_left _ _)
  have hX : ‖fun i : Fin S.slow.count =>
      lateralSlowProfiles G S.slow upper q R x (Fin.castAdd 1 i)‖ < S.profileRadius :=
    lt_of_le_of_lt
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
        norm_le_pi_norm (lateralSlowProfiles G S.slow upper q R x) (Fin.castAdd 1 i))
      hroom_lt
  have hη : ‖(fun i : Fin S.ordinaryDimension =>
      x.2.2 (Fin.natAdd (S.slow.count + 1) i)) - complexify S.parameterCenter‖ < S.parameterRadius :=
    hx.2.2.2.trans hparameter
  exact S.larger_room _ v _ hX hv hη

end Hilbert16.AdditiveA
