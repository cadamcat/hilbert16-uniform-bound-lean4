import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.JacobianColumns
import Hilbert16.CleanRoom.Calculus.OldBandRead
import Hilbert16.CleanRoom.Calculus.OldTubeEquation
import Hilbert16.CleanRoom.Calculus.OriginalComplexColumns
import Hilbert16.LocalElimination.TestLaws
/-! # The contraction margin from the selected old comparison jets -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.LocalElimination

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}

private theorem realUnknownJacobian_strict (J : ComplexSpace q ≃L[ℝ] ComplexSpace q) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ D : ComplexSpace q →L[ℝ] ComplexSpace q,
      (∀ j, ‖(J.toContinuousLinearMap - D) (Pi.single j (1 : ℂ))‖ ≤ ε) →
      (∀ j, ‖(J.toContinuousLinearMap - D) (Pi.single j Complex.I)‖ ≤ ε) →
      ‖ContinuousLinearMap.id ℝ (ComplexSpace q) - J.symm.toContinuousLinearMap.comp D‖ < (1 / 2 : ℝ) := by
  let K := ‖J.symm.toContinuousLinearMap‖
  let ε := (1 / 4 : ℝ) / ((K + 1) * (2 * q + 1))
  have K_nonneg : 0 ≤ K := norm_nonneg _
  have divisor_pos : 0 < (K + 1) * (2 * (q : ℝ) + 1) := by positivity
  have ε_pos : 0 < ε := div_pos (by norm_num) divisor_pos
  refine ⟨ε, ε_pos, fun D real imaginary => ?_⟩
  have identity : ContinuousLinearMap.id ℝ (ComplexSpace q) - J.symm.toContinuousLinearMap.comp D =
      J.symm.toContinuousLinearMap.comp (J.toContinuousLinearMap - D) := by
    apply ContinuousLinearMap.ext
    intro x
    change x - J.symm (D x) = J.symm (J x - D x)
    simp
  rw [identity]
  calc
    _ ≤ K * ‖J.toContinuousLinearMap - D‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ K * (2 * q * ε) :=
      mul_le_mul_of_nonneg_left (unknownJacobian_norm_le_of_columns _ ε_pos.le real imaginary) K_nonneg
    _ ≤ (K + 1) * ((2 * q + 1) * ε) := by
      refine mul_le_mul (le_add_of_nonneg_right zero_le_one) ?_ (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ε_pos.le
    _ = (1 / 4 : ℝ) := by
      unfold ε
      field_simp [show K + 1 ≠ 0 by positivity, show 2 * (q : ℝ) + 1 ≠ 0 by positivity]
    _ < (1 / 2 : ℝ) := by norm_num

/-- A fixed accuracy on the old independent jets suffices for the
strict contraction comparison at every selected old test in the broad
fiber. Both the equation and the estimate read the same old mark.
Source: `04-calculus.tex:839–855,889–906`. -/
theorem oldComparisonJetMargin (P : OrdinaryImplicitProblem Tag F n q b u)
    (J : ComplexSpace q ≃L[ℝ] ComplexSpace q) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {sign : Bool} {band : Fin m} {mark : Tag}
        {y : ComplexSpace (n + k)} {z : ℂ} {x : ComplexSpace q}
        {law : ∀ i, ComplexDatumLaw (P.equation i)}
        {request : Fin q → PacketRequest m (n + q) k (Fin.append b u)}
        (reads : ∀ i, OldBandRead (law i) (request i) sign band 0 z (ordinaryGraphInput y x)),
        (∀ i, (reads i).mark = mark) →
        (∀ i j : Fin q, ∀ imaginary : Bool,
          ‖J (Pi.single j (if imaginary then Complex.I else 1)) i -
            (reads i).jet [(Fin.castAdd k (Fin.natAdd n j), imaginary)]‖ ≤ ε) →
        ‖ContinuousLinearMap.id ℝ (ComplexSpace q) - J.symm.toContinuousLinearMap.comp
          (fderiv ℝ (fun a => originalComparisonEquation P sign band mark (y, a)) x)‖ < (1 / 2 : ℝ) := by
  obtain ⟨ε, positive, margin⟩ := realUnknownJacobian_strict J
  refine ⟨ε, positive, ?_⟩
  intro sign band mark y z x law request reads same jets
  have actual (i : Fin q) := (reads i).representative
  have covered (i : Fin q) :
      Nonempty (RepresentativeAt ((P.equation i).raw sign ⟨band.castSucc, 0⟩) mark (ordinaryGraphInput y x)) := by
    obtain ⟨rep, _⟩ := actual i
    exact ⟨⟨rep.representative, rep.contains, rep.same_lift.trans (same i)⟩⟩
  let D := fderiv ℝ (fun a => originalComparisonEquation P sign band mark (y, a)) x
  have column (j : Fin q) (imaginary : Bool) :
      ‖(J.toContinuousLinearMap - D) (Pi.single j (if imaginary then Complex.I else 1))‖ ≤ ε := by
    apply (pi_norm_le_iff_of_nonneg positive.le).mpr
    intro i
    obtain ⟨rep, values⟩ := actual i
    let r : RepresentativeAt ((P.equation i).raw sign ⟨band.castSucc, 0⟩) mark (ordinaryGraphInput y x) :=
      ⟨rep.representative, rep.contains, rep.same_lift.trans (same i)⟩
    change ‖J (Pi.single j (if imaginary then Complex.I else 1)) i -
      D (Pi.single j (if imaginary then Complex.I else 1)) i‖ ≤ ε
    rw [show D (Pi.single j (if imaginary then Complex.I else 1)) i = _ from
      originalComparisonColumn P covered i j imaginary r]
    change ‖J (Pi.single j (if imaginary then Complex.I else 1)) i -
      complexIndependentJet [(Fin.castAdd k (Fin.natAdd n j), imaginary)]
        (((P.equation i).raw sign ⟨band.castSucc, 0⟩).value rep.representative) (ordinaryGraphInput y x)‖ ≤ ε
    rw [← values]
    exact jets i j imaginary
  exact margin D (fun j => column j false) (fun j => column j true)

#print axioms oldComparisonJetMargin

end Hilbert16.CleanRoom
