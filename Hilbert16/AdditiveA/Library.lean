import Hilbert16.AdditiveA.PassagePackets
import Hilbert16.AdditiveA.Pending.LibrarySizeAperture
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveALibrarySize
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.Compatible
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
/-!
# The damped additive retestable library

The numerical input bounds are the smaller of the packet fraction and `1/32`
of the common profile, fiber and parameter rooms (the amplitude also of the
lateral aperture), with the model's threshold;
every compatible certificate then has a retestable primitive library.
Source: `06-additive.tex:11–15,1065–1089,1173–1434,1436–1748`;
`08-mixed.tex:1426–1469`; `10-terminal.tex:76–80`.
-/

noncomputable section

namespace Hilbert16.Blueprint.Packages

open Elimination Hilbert16.AdditiveA

/-- The damped additive library with fixed-fraction input bounds.
Source: `06-additive.tex:11–15,1065–1089,1173–1434,1436–1748`;
`08-mixed.tex:1426–1469`; `10-terminal.tex:76–80`. -/
theorem additive_a_retestable_library_proof :
    ∃ κ : AdditiveARoomData → ℝ, (∀ D, 0 < κ D) ∧ ∀ {S : AdditiveASpec}
      {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
      (P : AdditiveACommonPrimitives A), ∃ B : AdditiveALibrarySize P,
        κ (additiveARoomData S) *
            min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt ≤ B.amplitude ∧
        κ (additiveARoomData S) * P.parameterRadius ≤ B.parameterRadius ∧
        ∀ (a : ℕ) (K : ScalarKernel a) (C : AdditiveACertificate K S), B.Compatible C →
          Nonempty (RetestablePrimitiveLibrary (.additiveA S C)) := by
  obtain ⟨c, hc, hpackets⟩ := additive_a_packets_of_small_inputs
  let κ : AdditiveARoomData → ℝ := fun D => min (c D) (1 / 32)
  have hκ : ∀ D, 0 < κ D := fun D => lt_min (hc D) (by norm_num)
  refine ⟨κ, hκ, fun {S} {L} {A} P => ?_⟩
  obtain ⟨θ, hθ, hlib⟩ := hpackets P
  obtain ⟨B, hBθ, hBa, hBp⟩ := exists_library_size_aperture P (κ (additiveARoomData S)) θ (hκ _)
    (min_le_right _ _) hθ
  have hm : 0 ≤ min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt :=
    le_min (le_min P.profileRadius_positive.le A.formal.fiberRadius_positive.le)
      L.geometry.tilt_positive.le
  refine ⟨B, le_of_eq hBa.symm, le_of_eq hBp.symm, fun a K C hC => ?_⟩
  obtain ⟨hthreshold, hamplitude, hparameter⟩ := hC
  refine hlib a K C (hBθ ▸ hthreshold) ?_ ?_
  · exact hamplitude.trans (hBa ▸ mul_le_mul_of_nonneg_right (min_le_left _ _) hm)
  · exact hparameter.trans (hBp ▸ mul_le_mul_of_nonneg_right (min_le_left _ _)
      P.parameterRadius_positive.le)

#print axioms additive_a_retestable_library_proof

end Hilbert16.Blueprint.Packages
