import Hilbert16.Blueprint.Interfaces.SimultaneousPreparation
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.BoxRecursion
import Hilbert16.RegularSubdivision.Box.PreparedBoxJetSelectors
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ClockCellRestrictions
import Hilbert16.ScalarSubdivision.CoefficientClockSubdivision
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.DefinableBoxScales
import Hilbert16.ScalarSubdivision.PreparedBoxScaleRegularity
import Hilbert16.ScalarSubdivision.PreparedClockSubdivision
/-! # Global finite open jet selectors for arbitrary scalar boxes -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (AnalyticCellPartition PreparedFamily SimultaneousPreparation)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- A fixed scale preparation gives finite open selectors of the entire
physical piece for every later admissible threshold list. Every child
keeps the original scalar coordinates and field.
Source: 09-subdivision.tex:355–363,433–470,566–573. -/
theorem exists_preparedBoxJetSubdivision_reg (P : ScalarIdentityPiece A) (B : UniformBoxForm P)
    {U : Set (Space (a + 1))} (E : AnalyticCellPartition U)
    (Q : ∀ c, PreparedFamily (E.cell c) (boxScalePreparationData P B))
    (hbase : ∀ x ∈ P.region, clockBasePoint P x ∈ U) {ε : ℕ → ℝ}
    (hpositive : ∀ j ≤ B.order, 0 < ε j)
    (hε : ∑ j ∈ Finset.range (B.order + 1), ε j < 1) :
    ∃ T : ScalarPieceSubdivision P, ∀ l, ∃ c : OpenClockCell E,
      ∃ i : Fin (B.order + 1), T.piece l = preparedBoxJetSelectorPiece_reg P B
        (E.definableCell c.val) c.property (Q c.val) ε i.val := by
  classical
  obtain ⟨S, hS⟩ := exists_clockCellRestrictionSubdivision P E hbase
  have hchildren (l : Fin S.count) : ∃ F : ScalarPieceSubdivision (S.piece l),
      ∀ v, ∃ c : OpenClockCell E, ∃ i : Fin (B.order + 1),
        F.piece v = preparedBoxJetSelectorPiece_reg P B
          (E.definableCell c.val) c.property (Q c.val) ε i.val := by
    obtain ⟨c, hc⟩ := hS l
    rw [hc]
    exact ⟨preparedBoxJetSelectorSubdivision_reg P B (E.definableCell c.val) c.property (Q c.val)
      hpositive hε, fun i => ⟨c, i, rfl⟩⟩
  choose F hF using hchildren
  obtain ⟨T, hT⟩ := S.exists_compose_reg F
  refine ⟨T, fun l => ?_⟩
  obtain ⟨j, v, hv⟩ := hT l
  rw [hv]
  exact hF j v

/-- The scale and all its open cell preparations are fixed before
choosing any of the jet thresholds, for an arbitrary uniform box.
Source: 09-subdivision.tex:355–363,433–470. -/
theorem UniformBoxForm.open_jet_selector_family_of_preparation_reg
    (hPrep : SimultaneousPreparation) {P : ScalarIdentityPiece A} (B : UniformBoxForm P) :
    ∃ E : AnalyticCellPartition {v ∈ scalarClockDomain P | v (Fin.last a) ≠ 0},
      ∃ Q : ∀ c, PreparedFamily (E.cell c) (boxScalePreparationData P B),
        ∀ ε : ℕ → ℝ, (∀ j ≤ B.order, 0 < ε j) →
          (∑ j ∈ Finset.range (B.order + 1), ε j < 1) →
          ∃ T : ScalarPieceSubdivision P, ∀ l, ∃ c : OpenClockCell E,
            ∃ i : Fin (B.order + 1), T.piece l = preparedBoxJetSelectorPiece_reg P B
              (E.definableCell c.val) c.property (Q c.val) ε i.val := by
  classical
  obtain ⟨E, hE⟩ := hPrep a 1 (scalarClockDomain P) (boxScalePreparationData P B)
    (scalarClockDomain_definable P) (fun _ => scalarBoxScale_definable P B)
  let Q := fun c => Classical.choice (hE c)
  refine ⟨E, Q, fun ε hpositive hε => ?_⟩
  apply exists_preparedBoxJetSubdivision_reg P B E Q (fun x hx => ?_) hpositive hε
  rw [clockBasePoint_eq]
  exact ⟨scalarClockDomain_actual P hx, by simpa only [Fin.snoc_last] using ne_of_gt (P.positive_clock x hx)⟩

theorem UniformBoxForm.open_jet_selector_family_reg {P : ScalarIdentityPiece A} (B : UniformBoxForm P) :
    ∃ E : AnalyticCellPartition {v ∈ scalarClockDomain P | v (Fin.last a) ≠ 0},
      ∃ Q : ∀ c, PreparedFamily (E.cell c) (boxScalePreparationData P B),
        ∀ ε : ℕ → ℝ, (∀ j ≤ B.order, 0 < ε j) →
          (∑ j ∈ Finset.range (B.order + 1), ε j < 1) →
          ∃ T : ScalarPieceSubdivision P, ∀ l, ∃ c : OpenClockCell E,
            ∃ i : Fin (B.order + 1), T.piece l = preparedBoxJetSelectorPiece_reg P B
              (E.definableCell c.val) c.property (Q c.val) ε i.val :=
  UniformBoxForm.open_jet_selector_family_of_preparation_reg Packages.simultaneous_preparation B

#print axioms exists_preparedBoxJetSubdivision_reg
#print axioms UniformBoxForm.open_jet_selector_family_of_preparation_reg
#print axioms UniformBoxForm.open_jet_selector_family_reg

end Hilbert16.ScalarSubdivision
