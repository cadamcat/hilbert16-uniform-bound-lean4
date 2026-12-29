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

end Hilbert16.Blueprint
