import Hilbert16.AdditiveA.LateralParts
import Hilbert16.AdditiveA.Pending.FieldSchwarz
import Hilbert16.AdditiveA.Pending.LateralFieldRoom
import Hilbert16.AdditiveA.Pending.LateralProfileRoom
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAFieldValue
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-!
# The field and its state Lipschitz constant for small amplitudes

For amplitudes with `2 ρ · growth < ρ_S` and `ρ · growth < 1/4`, the lateral profiles are at
most `2 ρ · growth`, the field is defined on the lateral arguments, and on half the state disk
the field and its state Lipschitz constant are of the order of the amplitudes.
Source: `06-additive.tex:28–61,206–213`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Profile, field and Lipschitz bounds for small amplitudes.
Source: `06-additive.tex:28–61,206–213`. -/
theorem lateral_small_estimates (S : AdditiveASpec) (G : AdditiveLateralGeometry)
    (hG : StandardGeometry G) (ρ η : ℝ) (hρ : 0 < ρ) (hηS : η < S.parameterRadius)
    (h2u : 2 * (ρ * lateralProfileGrowth S.slow) < S.profileRadius)
    (hu14 : ρ * lateralProfileGrowth S.slow < 1 / 4) :
    LateralFieldRoom S G ρ η ∧ ∀ upper q R, G.threshold < q → 4 * q < R →
      ∀ x ∈ additiveAParameterDomain G S ρ η upper q R,
        ‖lateralSlowProfiles G S.slow upper q R x‖ ≤ 2 * (ρ * lateralProfileGrowth S.slow) ∧
        ∀ v v' : ℂ, ‖v‖ ≤ S.stateRadius / 2 → ‖v'‖ ≤ S.stateRadius / 2 →
          ‖additiveAFieldValue G S upper q R x v‖ ≤
            S.field.bound * (2 * (ρ * lateralProfileGrowth S.slow)) / S.profileRadius ∧
          ‖additiveAFieldValue G S upper q R x v - additiveAFieldValue G S upper q R x v'‖ ≤
            2 * S.field.bound * (2 * (ρ * lateralProfileGrowth S.slow)) /
              (S.profileRadius * S.stateRadius) * ‖v - v'‖ := by
  set g := lateralProfileGrowth S.slow with hgdef
  have hg : 1 ≤ g := one_le_lateralProfileGrowth S.slow
  have hρS := S.profileRadius_positive
  have hbound := S.field.bound_positive
  have hrS := S.stateRadius_positive
  have hroomS : LateralProfileRoom S G ρ η := by
    apply lateral_profile_room S G hG ρ η hρ
    have : ρ * g < S.profileRadius := by nlinarith
    exact lt_min this hu14
  have hfield : LateralFieldRoom S G ρ η := lateral_field_room S G ρ η hηS hroomS
  let S' : AdditiveASpec :=
    { S with
      profileRadius := 2 * (ρ * g)
      profileRadius_positive := by positivity
      larger_room := fun X v η' hX hv hη' => S.larger_room X v η' (hX.trans h2u) hv hη' }
  have hroom' : LateralProfileRoom S' G ρ η := by
    apply lateral_profile_room S' G hG ρ η hρ
    show ρ * g < min (2 * (ρ * g)) (1 / 4)
    have : 0 < ρ * g := by positivity
    exact lt_min (by linarith) hu14
  refine ⟨hfield, fun upper q R hq hR x hx => ?_⟩
  have hprof : ‖lateralSlowProfiles G S.slow upper q R x‖ ≤ 2 * (ρ * g) :=
    ((hroom' upper q R x hq hR hx).trans_le (min_le_left _ _)).le
  have hXle : ‖(fun i : Fin S.slow.count =>
      lateralSlowProfiles G S.slow upper q R x (Fin.castAdd 1 i))‖ ≤ 2 * (ρ * g) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i => ?_)
    exact (norm_le_pi_norm _ _).trans hprof
  have hηle : ‖(fun i : Fin S.ordinaryDimension => x.2.2 (Fin.natAdd (S.slow.count + 1) i)) -
      complexify S.parameterCenter‖ < S.parameterRadius := hx.2.2.2.trans hηS
  refine ⟨hprof, fun v v' hv hv' => ?_⟩
  have hest := field_profile_estimates S _ v v' _ (hXle.trans_lt h2u) hv hv' hηle
  refine ⟨hest.1.trans ?_, hest.2.trans ?_⟩
  · gcongr
  · gcongr

end Hilbert16.AdditiveA
