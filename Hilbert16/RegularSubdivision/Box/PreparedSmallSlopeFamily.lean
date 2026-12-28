import Hilbert16.Blueprint.Interfaces.SimultaneousPreparation
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.PreparedSmallSlopeBoxes
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.PreparedCriticalRadius
import Hilbert16.ScalarSubdivision.PreparedPureScales
import Hilbert16.ScalarSubdivision.PreparedUnitBounds
/-! # A finite prepared family of actual lower-order inner children -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalyticOn PreparedFamily parameterBase
  AnalyticCellPartition SimultaneousPreparation)

variable {d a m : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
  {B : UniformBoxForm P} {n : ℕ} {θ : ℝ}

namespace RegularCriticalBranch

theorem preparationCell_subset_reg (C : RegularCriticalBranch P B n θ)
    (D : AnalyticCellPartition {q ∈ C.center.base | q (Fin.last a) ≠ 0}) (c : Fin D.count) :
    D.cell c ⊆ C.center.base := fun q hq => ((D.cover q).mpr ⟨c, hq⟩).1

def PreparedSmallSlopeFamily_reg (C : RegularCriticalBranch P B n θ)
    (earlier : Fin m → Space (a + 1) → ℝ) (H : ℝ) : Prop :=
  ∃ D : AnalyticCellPartition {q ∈ C.center.base | q (Fin.last a) ≠ 0},
    ∃ Q : ∀ c, PreparedFamily (D.cell c) (C.preparationData earlier),
      ∃ K δ α : ℝ, 1 ≤ K ∧ 0 < δ ∧ 0 < α ∧
        (∀ c q, q ∈ D.cell c →
          K⁻¹ * PreparedFamily.pureRepresentative (Q c) (radiusIndex n m) q ≤ C.radius q ∧
            C.radius q ≤ K * PreparedFamily.pureRepresentative (Q c) (radiusIndex n m) q) ∧
        ∀ c (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ D.cell c}),
          (∀ q ∈ D.cell c, C.radius q = 0) ∨
            ∃ hne : ∀ p ∈ parameterBase (D.cell c), (Q c).coefficient (radiusIndex n m) p ≠ 0,
              ∃ R : UniformBoxForm (C.preparedInnerChild_reg earlier (C.preparationCell_subset_reg D c)
                (D.definableCell c) hopen (Q c) hne δ α H), R.order = n ∧ R.radius = H

/-- The finite preparations and common thresholds are fixed before
selecting the lower-jet restrictions. Each open cell has zero radius
or an actual small-slope inner child of lower jet order.
Source: 09-subdivision.tex:433–510. -/
theorem exists_preparedSmallSlopeFamily_of_preparation_reg (hPrep : SimultaneousPreparation)
    (C : RegularCriticalBranch P B n θ) (hn : 0 < n)
    (earlier : Fin m → Space (a + 1) → ℝ)
    (hearlier : ∀ j, GloballySubanalyticOn C.center.base (earlier j))
    {H : ℝ} (hH : 0 < H) : C.PreparedSmallSlopeFamily_reg earlier H := by
  obtain ⟨D, Q, K, hK, hcompare⟩ := C.prepare_of_preparation hPrep earlier hearlier
  obtain ⟨δ, α, hδ, hα, hbox⟩ := C.exists_preparedSmallSlopeInnerBox_reg hn hK hH
  refine ⟨D, Q, K, δ, α, hK, hδ, hα, hcompare, ?_⟩
  intro c hopen
  rcases C.prepared_radius_dichotomy earlier (C.preparationCell_subset_reg D c) (Q c) with
    hzero | ⟨hcoeff, _⟩
  · exact Or.inl hzero
  · let hne : ∀ p ∈ parameterBase (D.cell c), (Q c).coefficient (radiusIndex n m) p ≠ 0 :=
      fun p hp => ne_of_gt (hcoeff p hp)
    right
    exact ⟨hne, hbox earlier (D.cell c) (C.preparationCell_subset_reg D c)
      (D.definableCell c) hopen (Q c) hne (hcompare c)⟩

theorem exists_preparedSmallSlopeFamily_reg (C : RegularCriticalBranch P B n θ) (hn : 0 < n)
    (earlier : Fin m → Space (a + 1) → ℝ)
    (hearlier : ∀ j, GloballySubanalyticOn C.center.base (earlier j))
    {H : ℝ} (hH : 0 < H) : C.PreparedSmallSlopeFamily_reg earlier H :=
  C.exists_preparedSmallSlopeFamily_of_preparation_reg Packages.simultaneous_preparation hn earlier hearlier hH

end RegularCriticalBranch

#print axioms RegularCriticalBranch.preparationCell_subset_reg
#print axioms RegularCriticalBranch.exists_preparedSmallSlopeFamily_of_preparation_reg
#print axioms RegularCriticalBranch.exists_preparedSmallSlopeFamily_reg

end Hilbert16.ScalarSubdivision
