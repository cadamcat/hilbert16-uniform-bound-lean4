import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointField
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointIdentity
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.HolomorphicField
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.LayerCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.LocalProfiles
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedSpec
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.ZeroBase
import Hilbert16.TerminalModels.ComplexActionProfiles
/-! # Translation from normalized residual states to the original field

The uncapped analytic field contains every translated normalized solution.
Its source and speed agree exactly with the independent bounded field.
Source: 10-terminal.tex:890–945,973–1029.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.TerminalAnnuli

variable (S : AdditiveBSpec)

theorem endpointArgs_translation (p : Space (segmentCount S)) (reference t z : ℝ) :
    timeArgument S (complexify (endpointArgs S p t (reference + z))) =
      timeArgument S (complexify (endpointArgs S p t z)) ∧
    profileTuple S 0 (complexify (endpointArgs S p t (reference + z))) =
      profileTuple S reference (complexify (endpointArgs S p t z)) ∧
    source S 0 (complexify (endpointArgs S p t (reference + z))) =
      source S reference (complexify (endpointArgs S p t z)) := by
  have ht : timeArgument S (complexify (endpointArgs S p t (reference + z))) =
      timeArgument S (complexify (endpointArgs S p t z)) := by
    simp [timeArgument, time, control, complexify, endpointArgs]
  have hχ : slowProfile S (complexify (endpointArgs S p t (reference + z))) =
      slowProfile S (complexify (endpointArgs S p t z)) := by
    unfold slowProfile
    rw [ht]
    simp only [slow, endpointArgs, complexify, Fin.append_left, Fin.append_right]
  have hE : leftProfile S (complexify (endpointArgs S p t (reference + z))) =
      leftProfile S (complexify (endpointArgs S p t z)) := by
    unfold leftProfile
    rw [ht]
    simp only [left, endpointArgs, complexify, Fin.append_left, Fin.append_right]
  have hH : rightProfile S (complexify (endpointArgs S p t (reference + z))) =
      rightProfile S (complexify (endpointArgs S p t z)) := by
    unfold rightProfile
    rw [ht]
    simp only [right, endpointArgs, complexify, Fin.append_left, Fin.append_right]
  have hz : (0 : ℂ) + state S (complexify (endpointArgs S p t (reference + z))) =
      (reference : ℂ) + state S (complexify (endpointArgs S p t z)) := by
    change (0 : ℂ) + ((reference + z : ℝ) : ℂ) = (reference : ℂ) + (z : ℂ)
    simp only [zero_add, Complex.ofReal_add]
  have hη : ordinary S (complexify (endpointArgs S p t (reference + z))) =
      ordinary S (complexify (endpointArgs S p t z)) := by
    ext i
    simp only [ordinary, endpointArgs, complexify, Fin.append_right]
  refine ⟨ht, ?_, ?_⟩
  · unfold profileTuple
    simp only [Complex.ofReal_zero]
    rw [hχ, hE, hH, hz, hη]
  · unfold source
    simp only [Complex.ofReal_zero]
    rw [hχ, hE, hH, hz, hη]

variable {S} {reference : ℝ} {χ : Space S.slow.count}
  {η : Space S.ordinaryDimension} {δ M : ℝ}
  (R : SegmentFieldRoom S reference χ η δ M)

theorem normalized_endpointArgs (p : Space (segmentCount S)) (t z : ℝ) :
    toSlow S (layerArgs R.spec p t z) = endpointArgs S p t z := by
  dsimp only [SegmentFieldRoom.spec]
  change toSlow S (layerPack S t _ _ z _) = _
  rw [toSlow_layerPack]
  rfl

theorem normalized_endpoint_field (p : Space (segmentCount S)) (t z : ℝ)
    (hargs : complexify (layerArgs R.spec p t z) ∈ R.spec.field.domain) :
    (p, t, reference + z) ∈ endpointDomain S ∧
      Hilbert16.TerminalAnnuli.layerField R.spec p t z =
        endpointField S (p, t, reference + z) := by
  change toSlow S (complexify (layerArgs R.spec p t z)) ∈ (field S reference).domain at hargs
  rw [toSlow_real, normalized_endpointArgs R] at hargs
  have htr := endpointArgs_translation S p reference t z
  have hd : (p, t, reference + z) ∈ endpointDomain S := by
    change complexify (endpointArgs S p t (reference + z)) ∈ sourceDomain S 0
    constructor
    · change timeArgument S _ ∈ profileDomain
      rw [htr.1]
      exact hargs.1.1
    · change profileTuple S 0 _ ∈ box S
      rw [htr.2.1]
      exact hargs.1.2
  refine ⟨hd, ?_⟩
  unfold Hilbert16.TerminalAnnuli.layerField
  rw [R.spec_base_zero, zero_add]
  change layerRate S.left.count S.right.count (parameterCount S) p *
    (value S reference (toSlow S (complexify (layerArgs R.spec p t z)))).re = _
  have heq : toSlow S (complexify (layerArgs R.spec p t z)) =
      complexify (endpointArgs S p t z) :=
    (toSlow_real S _).trans (congrArg complexify (normalized_endpointArgs R p t z))
  rw [heq]
  change _ * (value S reference (complexify (endpointArgs S p t z))).re = _
  rw [value_eq S reference hargs.1]
  unfold endpointField rawValue
  rw [htr.1, htr.2.2]
  rfl

end Hilbert16.RawPackets.AdditiveBActionNormalization
