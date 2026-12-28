import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationAmplitude
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationJetSize
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.OrdinaryInterpolationFamilyInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Bump scales adapted to prescribed amplification weights -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.InversePackets.DatumEstimates
open Hilbert16.Blueprint

variable {n : ℕ} {b : Space n} {Q : OrdinaryInterpolationRequest n b}

/-- Shrinking the broad bump reduces its amplitude contribution while keeping
the prescribed positive jets and target-error term fixed.
Source: 04-calculus.tex:751–786. -/
theorem interpolationAmplitude_mono (D : OrdinaryInterpolationDatum Q) {c d : ℝ}
    (h : c ≤ d) : interpolationAmplitude D c ≤ interpolationAmplitude D d := by
  unfold interpolationAmplitude
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right h (norm_nonneg (D.jet 0 - b))) le_rfl) le_rfl

/-- Cap each broad bump using its actual value offset and a nonnegative
amplification weight. The original data and common vanishing envelope are
retained; the scheme's constants and threshold need no new choice.
Source: 04-calculus.tex:751–786. -/
def cappedBumpInterpolationInput {S : OrdinaryInterpolationScheme Q} {ι : Type}
    (I : OrdinaryInterpolationFamilyInput S ι) (weight : ι → ℝ)
    (nonnegative : ∀ i, 0 ≤ weight i) : OrdinaryInterpolationFamilyInput S ι where
  datum := I.datum
  bumpScale := fun i => min (I.bumpScale i)
    (1 / ((1 + ‖(I.datum i).jet 0 - b‖) * (1 + weight i)))
  bump_positive := by
    intro i
    apply lt_min (I.bump_positive i)
    have hw := nonnegative i
    positivity
  bump_le := fun i => (min_le_left _ _).trans (I.bump_le i)
  height_small := I.height_small
  amplitude_small := fun i => (interpolationAmplitude_mono _ (min_le_left _ _)).trans_lt
    (I.amplitude_small i)
  small := I.small
  amplitude_bound := fun i => (interpolationAmplitude_mono _ (min_le_left _ _)).trans
    (I.amplitude_bound i)

/-- The capped inputs retain every original numerical amplitude bound.
Source: 04-calculus.tex:765–786. -/
theorem cappedBumpInterpolationInput_amplitude_le {S : OrdinaryInterpolationScheme Q}
    {ι : Type} (I : OrdinaryInterpolationFamilyInput S ι) (weight : ι → ℝ)
    (nonnegative : ∀ i, 0 ≤ weight i) (i : ι) :
    interpolationAmplitude ((cappedBumpInterpolationInput I weight nonnegative).datum i)
        ((cappedBumpInterpolationInput I weight nonnegative).bumpScale i) ≤
      interpolationAmplitude (I.datum i) (I.bumpScale i) :=
  interpolationAmplitude_mono _ (min_le_left _ _)

/-- The broad-bump offset pays the chosen amplification weight member by
member, with the same unit bound. The other amplitude terms are retained.
Source: 04-calculus.tex:765–786. -/
theorem cappedBumpInterpolationInput_weighted_bound {S : OrdinaryInterpolationScheme Q}
    {ι : Type} (I : OrdinaryInterpolationFamilyInput S ι) (weight : ι → ℝ)
    (nonnegative : ∀ i, 0 ≤ weight i) (i : ι) :
    (cappedBumpInterpolationInput I weight nonnegative).bumpScale i *
        ‖(I.datum i).jet 0 - b‖ * (1 + weight i) ≤ 1 := by
  let J := cappedBumpInterpolationInput I weight nonnegative
  have hw := nonnegative i
  have positive : 0 < (1 + ‖(I.datum i).jet 0 - b‖) * (1 + weight i) := by positivity
  have bound : J.bumpScale i ≤ 1 / ((1 + ‖(I.datum i).jet 0 - b‖) * (1 + weight i)) :=
    min_le_right _ _
  have multiplied := (le_div_iff₀ positive).mp bound
  have extra : 0 ≤ J.bumpScale i * (1 + weight i) := by
    exact mul_nonneg (J.bump_positive i).le (by linarith only [hw])
  change J.bumpScale i * ‖(I.datum i).jet 0 - b‖ * (1 + weight i) ≤ 1
  nlinarith only [multiplied, extra]

end Hilbert16.InversePackets.DatumEstimates
