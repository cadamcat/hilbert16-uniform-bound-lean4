import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.UniformContours.SourceInputs.Uniform
/-!
# Uniform contours with the selected saturation and finite Taylor inputs

The constants and moduli are uniform for the one finite request, and the
first working room retains each sufficiently far anchor.
Source: 02-flags.tex:17–23,51–71,366–407,581–727,735–747;
03-separation.tex:91–109.
-/

namespace Hilbert16.PackageProofs.UniformContours

open Hilbert16.Blueprint

theorem flag_uniform_contours_of_source_inputs {m k : ℕ} {F : FlagSignature m k}
    {A : FlagSequence F} {B : ℝ} {X : ExplicitFlagPaths A B} {J N : ℕ}
    {V : ControlledPathVariations X J} (U : UniformPathEstimates V N) (hB : 0 < B)
    (weight power : ℝ) (hweight : 0 < weight) (hpower : 2 ≤ power ∧ power ≤ 4)
    (epsilonCeiling : Fin m → ℝ) (hepsilon : ∀ j, 0 < epsilonCeiling j)
    (hA : Saturated A) (hJ : 2 ≤ J) :
    Nonempty (UniformContourConstruction U weight power epsilonCeiling) :=
  uniform_contours_of_saturated U hB weight power hweight hpower epsilonCeiling hepsilon hA hJ

end Hilbert16.PackageProofs.UniformContours
