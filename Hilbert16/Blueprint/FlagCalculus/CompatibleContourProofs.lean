import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.FlagContours.Buffered
import Hilbert16.FlagContours.Nesting
import Hilbert16.FlagContours.Slice
import Hilbert16.FlagContours.Uniform
/-! # Contours from compatible band determinations -/

namespace Hilbert16.Blueprint

/-- The explicit signed phase comparison supplies nested buffered
contours with the original band determinations retained.
Source: 02-flags.tex:351–364,581–727; 03-separation.tex:86–90. -/
theorem flag_buffered_contours_of_compatible {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} {D : Bool → Fin m → BandDetermination P}
    {N : ℕ} {width start : ℝ} (H : PathEstimates P D N width start)
    (hwidth : 4 ≤ width) (A K : ℝ) (hA : 0 < A) (hK : 2 ≤ K ∧ K ≤ 4)
    (epsilonCeiling : Fin m → ℝ) (hepsilon : ∀ j, 0 < epsilonCeiling j)
    (hcompat : ∃ S1 : ℝ, H.BandCompatible S1) :
    Nonempty (ContourConstruction H A K epsilonCeiling) := by
  apply Hilbert16.FlagContours.buffered_contours_of_compatible
    H hwidth A K hA hK epsilonCeiling hepsilon
  rcases hcompat with ⟨S1, hS1⟩
  exact ⟨S1, by
    simpa only [PathEstimates.BandCompatible, Hilbert16.FlagContours.BandCompatible,
      Hilbert16.FlagContours.th, Hilbert16.FlagContours.lg] using hS1⟩

/-- Saturation and sufficient common Taylor order give uniform contours
for the actual controlled variations at all sufficiently late anchors.
Source: 02-flags.tex:366–553,581–727; 03-separation.tex:91–109. -/
theorem flag_uniform_contours_of_saturated {m k : ℕ} {F : FlagSignature m k}
    {A : FlagSequence F} {B : ℝ} {X : ExplicitFlagPaths A B} {J N : ℕ}
    {V : ControlledPathVariations X J} (U : UniformPathEstimates V N) (hB : 0 < B)
    (weight power : ℝ) (hweight : 0 < weight) (hpower : 2 ≤ power ∧ power ≤ 4)
    (epsilonCeiling : Fin m → ℝ) (hepsilon : ∀ j, 0 < epsilonCeiling j)
    (hA : Saturated A) (hJ : 2 ≤ J) :
    Nonempty (UniformContourConstruction U weight power epsilonCeiling) :=
  Hilbert16.FlagContours.uniform_contours_of_saturated
    U hB weight power hweight hpower epsilonCeiling hepsilon hA hJ

#print axioms flag_buffered_contours_of_compatible
#print axioms flag_uniform_contours_of_saturated

end Hilbert16.Blueprint
