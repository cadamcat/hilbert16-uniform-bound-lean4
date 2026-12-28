import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CompleteInterpolation
import Hilbert16.Blueprint.FlagCalculus.Interpolation.ComplexPathJet
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationAmplitude
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.ControlledOrdinaryInterpolants
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.OrdinaryInterpolationFamilyInput
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.CompleteInterpolationAllScales
import Hilbert16.Blueprint.Pending.OrdinaryRoomDriftStrip
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthBound
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.SelectedOrdinaryControl
/-! # Ordinary controls of the selected chart packet family -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint

/-- Select a common ordinary jet bound and modulus before the interpolation
data. When the packet tests carry those interpolants, the same strip gives
their room widths, room growth and vertical drift. The return to a smaller
ordinary room is individual. Source: `04-calculus.tex:46–77,751–786`. -/
theorem initialSelectedOrdinary_controls
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b}
    {Q : OrdinaryInterpolationRequest n b} (S : OrdinaryInterpolationScheme Q)
    (amplitudes : VanishingModulus) (order : R.jetOrder ≤ Q.derivativeOrder)
    (buffer : ℕ) :
    ∃ (bound : ℝ) (modulus : VanishingModulus), 0 < bound ∧
      ∀ {ι : Type} (I : OrdinaryInterpolationFamilyInput S ι), I.small = amplitudes →
      ∀ (selected : ∀ i, LowerJetInterpolant Q (I.datum i) S.scale (I.bumpScale i) S.constant)
        (test : ι → PacketTest F n b R),
        (∀ i, (test i).ordinary.value = (selected i).test.value ∧
          (test i).ordinary.real_reference = (selected i).test.real_reference ∧
          (test i).ordinary.domain = (selected i).test.domain ∧ (test i).ordinary.halfWidth = Q.width) →
        (∀ i, (test i).geometry.bufferPower ≤ buffer) →
        (∀ i (z : ℂ), |z.im| < (test i).ordinary.halfWidth → z ∈ (test i).ordinary.domain) ∧
        (∀ i sign j z, z ∈ ((test i).geometry.room sign j).domain →
          |z.im| < (test i).ordinary.halfWidth) ∧
        (∀ i j a u, a ≤ R.jetOrder →
          ‖realJet a (fun v => ((test i).ordinary.real_reference v j : ℂ)) u‖ ≤ bound) ∧
        (∀ i j a u, 0 < a → a ≤ R.jetOrder →
          ‖realJet a (fun v => ((test i).ordinary.real_reference v j : ℂ)) u‖ ≤ modulus.value u) ∧
        (∀ W : Set (Space n), IsOpen W → b ∈ W →
          ∀ i, ∃ start : ℝ, ∀ u, start ≤ u → (test i).ordinary.real_reference u ∈ W) ∧
        (∀ H : RateThreshold m, OrdinaryRoomGrowth test H) ∧ OrdinaryRoomDrift test ∧
        OrdinaryDerivativeTaylor (fun i => (test i).ordinary)
          (fun i sign j => ((test i).geometry.room sign j).domain) R.taylorOrder := by
  obtain ⟨modulus, bound, positive, controls⟩ :=
    selectedInterpolation_controls S amplitudes R.jetOrder
  refine ⟨bound, modulus, positive, ?_⟩
  intro ι I small selected test matching buffers
  obtain ⟨U, V, original, _, same, smallJets, jets⟩ := controls I small selected
  have selectedTest (i : ι) : (U.selected i).test = (selected i).test :=
    (U.actual_test i).symm.trans (original i)
  have references (i : ι) : (test i).ordinary.real_reference = (V.test i).real_reference :=
    (matching i).2.1.trans (same i).2.1.symm
  have domain (i : ι) : (test i).ordinary.domain = interpolationStrip Q.width :=
    (matching i).2.2.1.trans (selected i).domain
  have strip (i : ι) (z : ℂ) (height : |z.im| < (test i).ordinary.halfWidth) :
      z ∈ (test i).ordinary.domain := by
    rwa [domain i, ← (matching i).2.2.2]
  have width (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
      (hz : z ∈ ((test i).geometry.room sign j).domain) : |z.im| < (test i).ordinary.halfWidth := by
    have inStrip : z ∈ interpolationStrip Q.width := domain i ▸ ((test i).room_ordinary_range hz).1
    rw [(matching i).2.2.2]
    exact inStrip
  let derivativeBound := S.constant * S.radius
  have derivative (i : ι) (z : ℂ) (hz : z ∈ (test i).ordinary.domain) :
      ‖deriv (test i).ordinary.value z‖ ≤ derivativeBound := by
    rw [(matching i).1]
    have analytic := (selected i).test.holomorphic z ((matching i).2.2.1 ▸ hz)
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg S.constant_positive.le S.radius_positive.le)).mpr
    intro j
    have coord := ((hasDerivAt_pi.mp analytic.differentiableAt.hasDerivAt) j).deriv
    have first := (selected i).derivative_bound 1 one_pos (by omega) j z (domain i ▸ hz)
    change ‖deriv (fun w => (selected i).test.value w j) z‖ ≤
      S.constant * interpolationAmplitude (I.datum i) (I.bumpScale i) at first
    rw [coord] at first
    exact first.trans (mul_le_mul_of_nonneg_left (I.amplitude_small i).le S.constant_positive.le)
  refine ⟨strip, width, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j a u ha
    rw [references i]
    exact jets i j a ha u
  · intro i j a u ha horder
    rw [references i]
    exact smallJets i j a ha (horder.trans order) u
  · intro W openW contains i
    rw [references i]
    exact V.individual_return W openW contains i
  · intro H
    exact OrdinaryRoomGrowth.of_deriv_bound test H buffer buffers derivativeBound
      (fun i _ _ z hz _ _ => derivative i z ((test i).room_ordinary_range hz).1)
  · exact OrdinaryRoomDrift.of_strip_deriv test derivativeBound
      (fun i z _ _ => strip i z) width (fun i z hz _ _ => derivative i z hz)
  · have comparison := selectedInterpolants_ordinaryDerivativeTaylor U R.taylorOrder
      (fun i sign j => ((test i).geometry.room sign j).domain) (fun i sign j z hz => by
        rw [selectedTest i, ← (matching i).2.2.1]
        exact ((test i).room_ordinary_range hz).1)
    exact comparison.restrict id
      (fun i => by rw [id_eq, selectedTest i]; exact (matching i).1)
      (fun i => by rw [id_eq, selectedTest i]; exact (matching i).2.1)
      (fun _ _ _ _ hz => hz) le_rfl

#print axioms initialSelectedOrdinary_controls

end Hilbert16.FramePolynomial.ChartRoomAssembly
