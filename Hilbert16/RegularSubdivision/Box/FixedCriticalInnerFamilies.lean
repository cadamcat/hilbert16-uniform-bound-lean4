import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.PreparedInnerDrop
import Hilbert16.RegularSubdivision.Box.PreparedInnerDropFamilies
import Hilbert16.RegularSubdivision.Box.PreparedInnerFamilies
import Hilbert16.RegularSubdivision.Box.PreparedInnerSlopeBoxes
import Hilbert16.RegularSubdivision.Box.PreparedInnerSubdivision
import Hilbert16.RegularSubdivision.Box.PreparedSmallSlopeFamily
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchPhysicalField
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.FullCriticalPreparations
import Hilbert16.ScalarSubdivision.PreparedClockSubdivision
import Hilbert16.ScalarSubdivision.PreparedCriticalRadius
import Hilbert16.ScalarSubdivision.PreparedInnerCore
import Hilbert16.ScalarSubdivision.PreparedPureScales
import Hilbert16.ScalarSubdivision.PreparedUnitBounds
/-! # Actual inner families in a previously fixed full critical preparation -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (PreparedFamily parameterBase)

variable {d a m n : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    {B : UniformBoxForm P} {θ : ℝ} {C : RegularCriticalBranch P B n θ}
    {earlier : Fin m → Space (a + 1) → ℝ}

/-- All three inner alternatives use the existing preparation and one
cutoff for its entire finite cell family. No further preparation is needed.
Source: 09-subdivision.tex:433–470,479–526,566–573. -/
theorem FullCriticalPreparation.inner_box_family_reg (F : FullCriticalPreparation C earlier)
    (hn : 0 < n) {H : ℝ} (hH : 0 < H) :
    ∃ δ : ℝ, 0 < δ ∧ δ * H ≤ B.radius / 4 ∧ ∀ c : OpenClockCell F.partition,
      (∀ v ∈ F.partition.cell c.val, C.radius v = 0) ∨
        ∃ hne : ∀ p ∈ parameterBase (F.partition.cell c.val),
            (F.prepared c.val).coefficient (RegularCriticalBranch.radiusIndex n m) p ≠ 0,
          ∃ D : ScalarPieceSubdivision (preparedInnerCorePiece C.positiveCenterPiece
            (F.partition.definableCell c.val) c.property (F.prepared c.val)
            (RegularCriticalBranch.radiusIndex n m) hne δ H),
            ∀ j, (D.piece j).coordinate = (preparedInnerCorePiece C.positiveCenterPiece
                (F.partition.definableCell c.val) c.property (F.prepared c.val)
                (RegularCriticalBranch.radiusIndex n m) hne δ H).coordinate ∧
              (D.piece j).scalar = (preparedInnerCorePiece C.positiveCenterPiece
                (F.partition.definableCell c.val) c.property (F.prepared c.val)
                (RegularCriticalBranch.radiusIndex n m) hne δ H).scalar ∧
              ∃ Q : UniformBoxForm (D.piece j), Q.radius = H ∧ InnerBoxAlternative_reg Q n := by
  obtain ⟨δ, α, β, hδ, hδH, _, _, hboxes⟩ :=
    C.exists_preparedInnerSubdivision_reg hn F.constant_ge_one hH (m := m)
  refine ⟨δ, hδ, hδH, fun c => ?_⟩
  have hV := C.preparationCell_subset_reg F.partition c.val
  rcases C.prepared_radius_dichotomy earlier hV (F.prepared c.val) with hzero | ⟨hpos, _⟩
  · exact Or.inl hzero
  · let hne : ∀ p ∈ parameterBase (F.partition.cell c.val),
        (F.prepared c.val).coefficient (RegularCriticalBranch.radiusIndex n m) p ≠ 0 :=
      fun p hp => ne_of_gt (hpos p hp)
    exact Or.inr ⟨hne, hboxes earlier (F.partition.cell c.val) hV
      (F.partition.definableCell c.val) c.property (F.prepared c.val) hne (F.radius_bounds c.val)⟩

/-- An inherited absolute bound uses only the finite exponent list in the
existing preparation to exclude a second retention of the same order.
Source: 09-subdivision.tex:527–555,566–573. -/
theorem FullCriticalPreparation.inner_orderDrop_family_reg (F : FullCriticalPreparation C earlier)
    (hn : 0 < n) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ x ∈ P.region, ∀ z ∈ Metric.ball (0 : ℂ) (2 * B.radius),
      ‖B.extension (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 z‖ ≤ M)
    {H : ℝ} (hH : 0 < H) :
    ∃ δ : ℝ, 0 < δ ∧ δ * H ≤ B.radius / 4 ∧ ∀ c : OpenClockCell F.partition,
      (∀ v ∈ F.partition.cell c.val, C.radius v = 0) ∨
        ∃ hne : ∀ p ∈ parameterBase (F.partition.cell c.val),
            (F.prepared c.val).coefficient (RegularCriticalBranch.radiusIndex n m) p ≠ 0,
          ∃ D : ScalarPieceSubdivision (preparedInnerCorePiece C.positiveCenterPiece
            (F.partition.definableCell c.val) c.property (F.prepared c.val)
            (RegularCriticalBranch.radiusIndex n m) hne δ H),
            ∀ j, (D.piece j).coordinate = (preparedInnerCorePiece C.positiveCenterPiece
                (F.partition.definableCell c.val) c.property (F.prepared c.val)
                (RegularCriticalBranch.radiusIndex n m) hne δ H).coordinate ∧
              (D.piece j).scalar = (preparedInnerCorePiece C.positiveCenterPiece
                (F.partition.definableCell c.val) c.property (F.prepared c.val)
                (RegularCriticalBranch.radiusIndex n m) hne δ H).scalar ∧
              ∃ Q : UniformBoxForm (D.piece j), Q.radius = H ∧ (Q.order = n ∨ Q.order = 1) := by
  let γ (c : Fin F.partition.count) : ℚ :=
    (F.prepared c).exponent (RegularCriticalBranch.radiusIndex n m)
  obtain ⟨δ, hδ, hδH, hboxes⟩ :=
    C.exists_preparedInnerDrop_reg hn hM hbound γ F.constant_ge_one hH (m := m)
  refine ⟨δ, hδ, hδH, fun c => ?_⟩
  have hV := C.preparationCell_subset_reg F.partition c.val
  rcases C.prepared_radius_dichotomy earlier hV (F.prepared c.val) with hzero | ⟨hpos, _⟩
  · exact Or.inl hzero
  · let hne : ∀ p ∈ parameterBase (F.partition.cell c.val),
        (F.prepared c.val).coefficient (RegularCriticalBranch.radiusIndex n m) p ≠ 0 :=
      fun p hp => ne_of_gt (hpos p hp)
    exact Or.inr ⟨hne, hboxes earlier (F.partition.cell c.val) hV
      (F.partition.definableCell c.val) c.property (F.prepared c.val) hne
      ⟨c.val, rfl⟩ (F.radius_bounds c.val)⟩

#print axioms FullCriticalPreparation.inner_box_family_reg
#print axioms FullCriticalPreparation.inner_orderDrop_family_reg

end Hilbert16.ScalarSubdivision
