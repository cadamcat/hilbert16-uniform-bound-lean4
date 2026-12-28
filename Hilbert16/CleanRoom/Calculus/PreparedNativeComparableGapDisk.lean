import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.PreparedDiskRescale
import Hilbert16.CleanRoom.Calculus.PreparedNativeBackgroundDisk
/-! # The prepared disk of a gap comparable to its endpoints -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Metric Set Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- When an adjacent real gap controls both endpoint logarithms, their
native disks bound the complex signed difference on the disk of that
gap. Source: `02-flags.tex:449–505,508–529`. -/
theorem BandDetermination.comparableGap_bound_on_preparedDisk (D : BandDetermination P)
    {i j : Fin m} {u C : ℝ} (Cnonnegative : 0 ≤ C)
    (iLarge : 1 ≤ P.referenceLog i u) (jLarge : 1 ≤ P.referenceLog j u) (power : ℕ)
    (iBound : ∀ w ∈ closedBall (u : ℂ) (1 / (1 + Real.log (P.referenceLog i u)) ^ power),
      ‖D.logarithm i w‖ ≤ C * P.referenceLog i u)
    (jBound : ∀ w ∈ closedBall (u : ℂ) (1 / (1 + Real.log (P.referenceLog j u)) ^ power),
      ‖D.logarithm j w‖ ≤ C * P.referenceLog j u) :
    let gap := P.referenceLog i u - P.referenceLog j u
    1 ≤ gap → P.referenceLog i u ≤ 6 * gap → P.referenceLog j u ≤ 6 * gap →
      (1 + Real.log 6) ^ power ≤ 1 + Real.log gap →
        ∀ z ∈ closedBall (u : ℂ) (1 / (1 + Real.log gap) ^ (power + 1)),
          ‖D.logarithm i z - D.logarithm j z‖ ≤ 12 * C * gap := by
  intro gap gapLarge iLe jLe threshold z hz
  have insideI := preparedLogDisk_rescale (u : ℂ) iLarge gapLarge (by norm_num : (1 : ℝ) ≤ 6) iLe power threshold hz
  have insideJ := preparedLogDisk_rescale (u : ℂ) jLarge gapLarge (by norm_num : (1 : ℝ) ≤ 6) jLe power threshold hz
  calc
    _ ≤ ‖D.logarithm i z‖ + ‖D.logarithm j z‖ := norm_sub_le _ _
    _ ≤ C * P.referenceLog i u + C * P.referenceLog j u := add_le_add (iBound z insideI) (jBound z insideJ)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left iLe Cnonnegative,
      mul_le_mul_of_nonneg_left jLe Cnonnegative]

#print axioms BandDetermination.comparableGap_bound_on_preparedDisk

end Hilbert16.CleanRoom
