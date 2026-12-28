import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.RegularSubdivision.Box.EmptyInnerBoxes
import Hilbert16.RegularSubdivision.Box.PreparedInnerSlopeBoxes
import Hilbert16.RegularSubdivision.Box.PreparedRetentionExclusion
import Hilbert16.RegularSubdivision.Box.PreparedSmallSlopeBoxes
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchPhysicalField
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.PreparedClock
import Hilbert16.ScalarSubdivision.PreparedInnerCore
import Hilbert16.ScalarSubdivision.PreparedSlopeData
import Hilbert16.ScalarSubdivision.PreparedSlopeSubdivision
import Hilbert16.ScalarSubdivision.PreparedStateScaling
import Hilbert16.ScalarSubdivision.PreparedUnitBounds
import Hilbert16.ScalarSubdivision.SlopeRegimeSubdivision
/-! # Actual lower-order inner subdivisions under an inherited absolute bound -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic PreparedFamily parameterBase)

variable {d a m : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
  {B : UniformBoxForm P} {n : ℕ} {θ M : ℝ}

namespace RegularCriticalBranch

/-- The finite exponent list is fixed first. The inherited-bound cutoff
then removes every continuing same-order child from an actual finite
physical inner subdivision. Source: 09-subdivision.tex:527–550. -/
theorem exists_preparedInnerDrop_reg (C : RegularCriticalBranch P B n θ) (hn : 0 < n)
    (hM : 0 ≤ M)
    (hbound : ∀ x ∈ P.region, ∀ z ∈ Metric.ball (0 : ℂ) (2 * B.radius),
      ‖B.extension (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 z‖ ≤ M)
    {I : Type*} [Fintype I] (γ : I → ℚ) {K H : ℝ} (hK : 1 ≤ K) (hH : 0 < H) :
    ∃ δ : ℝ, 0 < δ ∧ δ * H ≤ B.radius / 4 ∧
      ∀ (earlier : Fin m → Space (a + 1) → ℝ) (V : Set (Space (a + 1)))
        (hV : V ⊆ C.center.base) (hdef : GloballySubanalytic V)
        (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ V})
        (Q : PreparedFamily V (C.preparationData earlier))
        (hne : ∀ p ∈ parameterBase V, Q.coefficient (radiusIndex n m) p ≠ 0),
        (∃ j, γ j = Q.exponent (radiusIndex n m)) →
        (∀ q ∈ V,
          K⁻¹ * PreparedFamily.pureRepresentative Q (radiusIndex n m) q ≤ C.radius q ∧
            C.radius q ≤ K * PreparedFamily.pureRepresentative Q (radiusIndex n m) q) →
        ∃ D : ScalarPieceSubdivision (preparedInnerCorePiece C.positiveCenterPiece hdef hopen Q
          (radiusIndex n m) hne δ H),
          ∀ j, (D.piece j).coordinate = (preparedInnerCorePiece C.positiveCenterPiece hdef hopen Q
              (radiusIndex n m) hne δ H).coordinate ∧
            (D.piece j).scalar = (preparedInnerCorePiece C.positiveCenterPiece hdef hopen Q
              (radiusIndex n m) hne δ H).scalar ∧
            ∃ F : UniformBoxForm (D.piece j), F.radius = H ∧ (F.order = n ∨ F.order = 1) := by
  obtain ⟨δb, α, β, hδb, hδbH, hα, hαβ, hboxes⟩ :=
    C.exists_preparedInnerSlopeBoxes_with_regime_reg hn hK hH (m := m)
  have hβ : 0 < β := hα.trans_le hαβ
  obtain ⟨δr, hδr, _, hcutoff⟩ := C.exists_prepared_retention_exclusion_reg hn hM hbound γ
    (show 0 < 2 * β by positivity) (m := m)
  let δ := min δb δr
  have hδH : δ * H ≤ B.radius / 4 :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hH.le).trans hδbH
  refine ⟨δ, lt_min hδb hδr, hδH, ?_⟩
  intro earlier V hV hdef hopen Q hne hlist hcompare
  obtain ⟨D, hD⟩ := exists_preparedInnerCoreSubdivision C.positiveCenterPiece hdef hopen Q
    (radiusIndex n m) hne (criticalLeadingSlot_reg n m) n
    (C.preparedLeading_definable_reg earlier hV hdef) (C.preparedLeading_nonzero_reg earlier hV)
    hα hαβ δ H
  refine ⟨D, fun j => ⟨(hD j).1, (hD j).2.1, ?_⟩⟩
  have hcore : (D.piece j).region ⊆ preparedInnerCoreRegion C.positiveCenterPiece hdef hopen Q
      (radiusIndex n m) hne δb H := by
    intro x hx
    have hc := D.subset j hx
    exact ⟨hc.1, hc.2.1, hc.2.2.1.trans_le (min_le_left _ _), hc.2.2.2⟩
  obtain ⟨F, hr, hcase⟩ := hboxes earlier V hV hdef hopen Q hne hcompare (D.piece j) hcore (hD j)
  have hexclude : ∀ x ∈ (D.piece j).region,
      preparedSlopeValue C.positiveCenterPiece Q (radiusIndex n m) (criticalLeadingSlot_reg n m) n x = 0 ∨
        2 * β < preparedSlopeValue C.positiveCenterPiece Q (radiusIndex n m) (criticalLeadingSlot_reg n m) n x := by
    intro x hx
    have hc := D.subset j hx
    rcases hcutoff earlier V hV hdef hopen Q hne hlist x hc.1 hc.2.1.le
      (hc.2.2.1.trans_le (min_le_right _ _)) with hzero | hlarge
    · exact Or.inl hzero.2
    · exact Or.inr hlarge
  obtain ⟨G, hrG, horder⟩ := exists_lowerOrderBox_of_excluded_retention_reg F hα hcase hexclude
  exact ⟨G, hrG.trans hr, horder⟩

end RegularCriticalBranch

#print axioms RegularCriticalBranch.exists_preparedInnerDrop_reg

end Hilbert16.ScalarSubdivision
