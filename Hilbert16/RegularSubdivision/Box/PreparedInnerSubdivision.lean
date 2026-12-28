import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.PreparedInnerSlopeBoxes
import Hilbert16.RegularSubdivision.Box.PreparedSmallSlopeBoxes
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchPhysicalField
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.PreparedInnerCore
import Hilbert16.ScalarSubdivision.PreparedSlopeSubdivision
import Hilbert16.ScalarSubdivision.PreparedStateScaling
import Hilbert16.ScalarSubdivision.PreparedUnitBounds
import Hilbert16.ScalarSubdivision.SlopeRegimeSubdivision
/-! # Finite actual prepared inner subdivisions with all three box alternatives -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic PreparedFamily parameterBase)

variable {d a m : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
  {B : UniformBoxForm P} {n : ℕ} {θ : ℝ}

namespace RegularCriticalBranch

/-- All actual inner slope children are obtained in one finite physical
subdivision. The common thresholds precede the preparation and its
lower-jet restrictions. Source: 09-subdivision.tex:479–550. -/
theorem exists_preparedInnerSubdivision_reg (C : RegularCriticalBranch P B n θ) (hn : 0 < n)
    {K H : ℝ} (hK : 1 ≤ K) (hH : 0 < H) :
    ∃ δ α β : ℝ, 0 < δ ∧ δ * H ≤ B.radius / 4 ∧ 0 < α ∧ α ≤ β ∧
      ∀ (earlier : Fin m → Space (a + 1) → ℝ) (V : Set (Space (a + 1)))
        (hV : V ⊆ C.center.base) (hdef : GloballySubanalytic V)
        (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
        (Q : PreparedFamily V (C.preparationData earlier))
        (hne : ∀ p ∈ parameterBase V, Q.coefficient (radiusIndex n m) p ≠ 0),
        (∀ q ∈ V,
          K⁻¹ * PreparedFamily.pureRepresentative Q (radiusIndex n m) q ≤ C.radius q ∧
            C.radius q ≤ K * PreparedFamily.pureRepresentative Q (radiusIndex n m) q) →
        ∃ D : ScalarPieceSubdivision (preparedInnerCorePiece C.positiveCenterPiece hdef hopen Q
          (radiusIndex n m) hne δ H),
          ∀ j, (D.piece j).coordinate = (preparedInnerCorePiece C.positiveCenterPiece hdef hopen Q
              (radiusIndex n m) hne δ H).coordinate ∧
            (D.piece j).scalar = (preparedInnerCorePiece C.positiveCenterPiece hdef hopen Q
              (radiusIndex n m) hne δ H).scalar ∧
            ∃ F : UniformBoxForm (D.piece j), F.radius = H ∧ InnerBoxAlternative_reg F n := by
  obtain ⟨δ, α, β, hδ, hδH, hα, hαβ, hboxes⟩ := C.exists_preparedInnerSlopeBoxes_reg hn hK hH (m := m)
  refine ⟨δ, α, β, hδ, hδH, hα, hαβ, ?_⟩
  intro earlier V hV hdef hopen Q hne hcompare
  obtain ⟨D, hD⟩ := exists_preparedInnerCoreSubdivision C.positiveCenterPiece hdef hopen Q
    (radiusIndex n m) hne (criticalLeadingSlot_reg n m) n
    (C.preparedLeading_definable_reg earlier hV hdef) (C.preparedLeading_nonzero_reg earlier hV)
    hα hαβ δ H
  exact ⟨D, fun j => ⟨(hD j).1, (hD j).2.1,
    hboxes earlier V hV hdef hopen Q hne hcompare (D.piece j) (D.subset j) (hD j)⟩⟩

end RegularCriticalBranch

#print axioms RegularCriticalBranch.exists_preparedInnerSubdivision_reg

end Hilbert16.ScalarSubdivision
