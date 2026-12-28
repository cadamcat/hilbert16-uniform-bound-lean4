import Hilbert16.AdditiveB.ResidualParts
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-! # The transformed state stays in the field box -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. `S.larger_room` with `X := fun i => lateralSlowProfiles … x.1 (Fin.castAdd 1 i)`
(`‖X‖ ≤ ‖profiles‖ < S.profileRadius` by `hprofile`, `norm_le_pi_norm`/`pi_norm_le_iff`),
`E`, `H`, `z := v` and `η := fun i => x.1.2.2 (Fin.natAdd (S.slow.count + 1) i)`, whose distance
to `complexify S.parameterCenter` is `< parameterRadius ≤ S.parameterRadius` by the second part of
the `radialProfileBox` membership in `hx`. -/
/-- A residual lateral point with small profiles, fast arguments in the profile box and a
state in the state box is a field argument. Source: `06-additive.tex:62–79,410–414`. -/
theorem residual_field_room_mem (S : AdditiveBSpec) (G : AdditiveLateralGeometry)
    (profileRadius parameterRadius stateRadius : ℝ) (upper : Bool) (q R : ℝ)
    (x : AdditiveBPoint S)
    (hx : x ∈ additiveBParameterDomain G S profileRadius parameterRadius stateRadius upper q R)
    (hprofile : ‖lateralSlowProfiles G S.slow upper q R x.1‖ < min S.profileRadius (1 / 4))
    (hη : parameterRadius ≤ S.parameterRadius) (E : ComplexSpace S.left.count)
    (H : ComplexSpace S.right.count) (hE : ‖E‖ < S.profileRadius) (hH : ‖H‖ < S.profileRadius)
    (v : ℂ) (hv : ‖v - (S.stateCenter : ℂ)‖ < S.stateRadius) :
    Fin.append (Fin.append (Fin.append (Fin.append
      (fun i => lateralSlowProfiles G S.slow upper q R x.1 (Fin.castAdd 1 i)) E) H)
        (fun _ : Fin 1 => v))
      (fun i => x.1.2.2 (Fin.natAdd (S.slow.count + 1) i)) ∈ S.field.domain := by
  have hprofiles : ‖lateralSlowProfiles G S.slow upper q R x.1‖ < S.profileRadius :=
    hprofile.trans_le (min_le_left _ _)
  have hX : ‖fun i : Fin S.slow.count =>
      lateralSlowProfiles G S.slow upper q R x.1 (Fin.castAdd 1 i)‖ < S.profileRadius :=
    lt_of_le_of_lt
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
        norm_le_pi_norm (lateralSlowProfiles G S.slow upper q R x.1) (Fin.castAdd 1 i))
      hprofiles
  have hparam : ‖(fun i : Fin S.ordinaryDimension =>
      x.1.2.2 (Fin.natAdd (S.slow.count + 1) i)) - complexify S.parameterCenter‖ <
        S.parameterRadius :=
    hx.2.2.1.2.trans_le hη
  exact S.larger_room _ E H v _ hX hE hH hv hparam

end Hilbert16.AdditiveB
