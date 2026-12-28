import Hilbert16.AdditiveB.Packets
import Hilbert16.AdditiveB.Pending.ResidualLibraryAperture
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveBCommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveBLibrarySize
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCoefficientLibrary
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
/-!
# The residual additive retestable library

The numerical input bounds are the smaller of the packet fraction and `1/32`
of the common profile, fast and ordinary rooms (the amplitude also of the
lateral aperture), with the model's threshold;
every compatible certificate then has a retestable primitive library.
Source: `06-additive.tex:11–15,1090–1434,1436–1748`; `08-mixed.tex:1426–1469`;
`10-terminal.tex:76–80`.
-/

noncomputable section

namespace Hilbert16.Blueprint.Packages

open Elimination Hilbert16.AdditiveB

/-- The residual additive library with fixed-fraction input bounds.
Source: `06-additive.tex:11–15,1090–1434,1436–1748`; `08-mixed.tex:1426–1469`;
`10-terminal.tex:76–80`. -/
theorem additive_b_retestable_library_proof :
    ∃ κ : AdditiveBRoomData → ℝ, (∀ D, 0 < κ D) ∧ ∀ {S : AdditiveBSpec}
      {T : AdditiveBResidualTransformation S} {A : AdditiveBSlowCoefficientLibrary T}
      (P : AdditiveBCommonPrimitives A), ∃ B : AdditiveBLibrarySize P,
        κ (additiveBRoomData S) *
            min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
              (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius) ≤ B.amplitude ∧
        κ (additiveBRoomData S) * P.ordinaryRadius ≤ B.inputRadius ∧
        κ (additiveBRoomData S) * P.ordinaryRadius ≤ B.parameterRadius ∧
        ∀ (a : ℕ) (K : ScalarKernel a) (C : AdditiveBCertificate K S), B.Compatible C →
          Nonempty (RetestablePrimitiveLibrary (.additiveB S C)) := by
  obtain ⟨c, hc, hpackets⟩ := additive_b_packets_of_small_inputs
  let κ : AdditiveBRoomData → ℝ := fun D => min (c D) (1 / 32)
  have hκ : ∀ D, 0 < κ D := fun D => lt_min (hc D) (by norm_num)
  refine ⟨κ, hκ, fun {S} {T} {A} P => ?_⟩
  obtain ⟨θ, hθ, hlib⟩ := hpackets P
  obtain ⟨B, hBθ, hBa, hBi, hBp⟩ := exists_residual_library_size_aperture P
    (κ (additiveBRoomData S)) θ (hκ _) (min_le_right _ _) hθ
  have hm : 0 ≤ min (min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
      (P.ordinaryRadius / T.stateRadius * A.formal.fastRadius) :=
    le_min (le_min (le_min P.profileRadius_positive.le A.formal.fastRadius_positive.le)
      T.geometry.tilt_positive.le)
      (mul_nonneg (div_nonneg P.ordinaryRadius_positive.le T.stateRadius_positive.le)
        A.formal.fastRadius_positive.le)
  have ho : 0 ≤ P.ordinaryRadius := P.ordinaryRadius_positive.le
  refine ⟨B, le_of_eq hBa.symm, le_of_eq hBi.symm, le_of_eq hBp.symm, fun a K C hC => ?_⟩
  obtain ⟨hthreshold, hamplitude, hinput, hparameter⟩ := hC
  refine hlib a K C (hBθ ▸ hthreshold) ?_ ?_ ?_
  · exact hamplitude.trans (hBa ▸ mul_le_mul_of_nonneg_right (min_le_left _ _) hm)
  · exact hinput.trans (hBi ▸ mul_le_mul_of_nonneg_right (min_le_left _ _) ho)
  · exact hparameter.trans (hBp ▸ mul_le_mul_of_nonneg_right (min_le_left _ _) ho)

#print axioms additive_b_retestable_library_proof

end Hilbert16.Blueprint.Packages
