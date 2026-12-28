import Hilbert16.Blueprint.Interfaces.SimultaneousPreparation
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.PreparedInnerDrop
import Hilbert16.RegularSubdivision.Box.PreparedSmallSlopeFamily
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchPhysicalField
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.PreparedCriticalRadius
import Hilbert16.ScalarSubdivision.PreparedInnerCore
import Hilbert16.ScalarSubdivision.PreparedPureScales
import Hilbert16.ScalarSubdivision.PreparedUnitBounds
/-! # Full prepared inner families with forced order decrease -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalyticOn PreparedFamily parameterBase
  AnalyticCellPartition SimultaneousPreparation)

variable {d a m : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
  {B : UniformBoxForm P} {n : ℕ} {θ M : ℝ}

namespace RegularCriticalBranch

def PreparedInnerDropFamily_reg (C : RegularCriticalBranch P B n θ)
    (earlier : Fin m → Space (a + 1) → ℝ) (H : ℝ) : Prop :=
  ∃ D : AnalyticCellPartition {q ∈ C.center.base | q (Fin.last a) ≠ 0},
    ∃ Q : ∀ c, PreparedFamily (D.cell c) (C.preparationData earlier),
      ∃ K δ : ℝ, 1 ≤ K ∧ 0 < δ ∧ δ * H ≤ B.radius / 4 ∧
        (∀ c q, q ∈ D.cell c →
          K⁻¹ * PreparedFamily.pureRepresentative (Q c) (radiusIndex n m) q ≤ C.radius q ∧
            C.radius q ≤ K * PreparedFamily.pureRepresentative (Q c) (radiusIndex n m) q) ∧
        ∀ c (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ D.cell c}),
          (∀ q ∈ D.cell c, C.radius q = 0) ∨
            ∃ hne : ∀ p ∈ parameterBase (D.cell c), (Q c).coefficient (radiusIndex n m) p ≠ 0,
              ∃ E : ScalarPieceSubdivision (preparedInnerCorePiece C.positiveCenterPiece
                (D.definableCell c) hopen (Q c) (radiusIndex n m) hne δ H),
                ∀ j, (E.piece j).coordinate = (preparedInnerCorePiece C.positiveCenterPiece
                    (D.definableCell c) hopen (Q c) (radiusIndex n m) hne δ H).coordinate ∧
                  (E.piece j).scalar = (preparedInnerCorePiece C.positiveCenterPiece
                    (D.definableCell c) hopen (Q c) (radiusIndex n m) hne δ H).scalar ∧
                  ∃ F : UniformBoxForm (E.piece j), F.radius = H ∧ (F.order = n ∨ F.order = 1)

/-- The complete finite preparation fixes every possible new exponent
before the cutoff forcing order decrease is chosen.
Source: 09-subdivision.tex:433–470,527–550. -/
theorem exists_preparedInnerDropFamily_of_preparation_reg (hPrep : SimultaneousPreparation)
    (C : RegularCriticalBranch P B n θ) (hn : 0 < n)
    (hM : 0 ≤ M)
    (hbound : ∀ x ∈ P.region, ∀ z ∈ Metric.ball (0 : ℂ) (2 * B.radius),
      ‖B.extension (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 z‖ ≤ M)
    (earlier : Fin m → Space (a + 1) → ℝ)
    (hearlier : ∀ j, GloballySubanalyticOn C.center.base (earlier j))
    {H : ℝ} (hH : 0 < H) : C.PreparedInnerDropFamily_reg earlier H := by
  obtain ⟨D, Q, K, hK, hcompare⟩ := C.prepare_of_preparation hPrep earlier hearlier
  let γ (c : Fin D.count) : ℚ := (Q c).exponent (radiusIndex n m)
  obtain ⟨δ, hδ, hδH, hdrop⟩ := C.exists_preparedInnerDrop_reg hn hM hbound γ hK hH (m := m)
  refine ⟨D, Q, K, δ, hK, hδ, hδH, hcompare, ?_⟩
  intro c hopen
  rcases C.prepared_radius_dichotomy earlier (C.preparationCell_subset_reg D c) (Q c) with
    hzero | ⟨hcoeff, _⟩
  · exact Or.inl hzero
  · let hne : ∀ p ∈ parameterBase (D.cell c), (Q c).coefficient (radiusIndex n m) p ≠ 0 :=
      fun p hp => ne_of_gt (hcoeff p hp)
    exact Or.inr ⟨hne, hdrop earlier (D.cell c) (C.preparationCell_subset_reg D c)
      (D.definableCell c) hopen (Q c) hne ⟨c, rfl⟩ (hcompare c)⟩

theorem exists_preparedInnerDropFamily_reg (C : RegularCriticalBranch P B n θ) (hn : 0 < n)
    (hM : 0 ≤ M)
    (hbound : ∀ x ∈ P.region, ∀ z ∈ Metric.ball (0 : ℂ) (2 * B.radius),
      ‖B.extension (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 z‖ ≤ M)
    (earlier : Fin m → Space (a + 1) → ℝ)
    (hearlier : ∀ j, GloballySubanalyticOn C.center.base (earlier j))
    {H : ℝ} (hH : 0 < H) : C.PreparedInnerDropFamily_reg earlier H :=
  C.exists_preparedInnerDropFamily_of_preparation_reg Packages.simultaneous_preparation hn
    hM hbound earlier hearlier hH

end RegularCriticalBranch

#print axioms RegularCriticalBranch.exists_preparedInnerDropFamily_of_preparation_reg
#print axioms RegularCriticalBranch.exists_preparedInnerDropFamily_reg

end Hilbert16.ScalarSubdivision
