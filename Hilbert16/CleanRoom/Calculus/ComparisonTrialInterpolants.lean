import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationPoint
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.ControlledOrdinaryInterpolants
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.OrdinaryInterpolationFamilyInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ComparisonAmplitude
import Hilbert16.CleanRoom.Calculus.ComparisonInterpolation
/-! # One ordinary interpolation family for all trial fibers -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint
open scoped ContDiff

variable {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {R : PacketRequest m n k b}

/-- One fixed interpolation scheme and one numerical start serve every
ordinary input in all the supplied broad trial fibers. Each selected
interpolant hits its literal complex trial point and carries the lower
real jets of the actual composite path. Source: `04-calculus.tex:695–786,825–855`. -/
theorem comparisonTrialInterpolants (Q : OrdinaryInterpolationRequest (n + q) (Fin.append b u))
    (branch : Space (n + k) → Space q) (jets heights : VanishingModulus)
    {K : ℝ} (nonnegative : 0 ≤ K) :
    ∃ (S : OrdinaryInterpolationScheme Q) (start : ℝ),
      ∀ (ι : Type) (test : ι → PacketTest F n b R) (z : ι → ℂ) (trial : ι → ComplexSpace q),
        (∀ i, start ≤ (z i).re) →
        (∀ i, (z i).im ≠ 0) →
        (∀ i j, ContDiffAt ℝ Q.matchOrder (fun t => compositeOldReference (test i) branch t j) (z i).re) →
        (∀ i, (fun j => (compositeOldReference (test i) branch (z i).re j : ℂ)) ∈ Q.room.smaller) →
        (∀ i, ‖compositeOldReference (test i) branch (z i).re - Fin.append b u‖ ≤ K) →
        (∀ i a, 0 < a → a ≤ Q.matchOrder → ∀ j,
          ‖realJet a (fun t => (compositeOldReference (test i) branch t j : ℂ)) (z i).re‖ ≤
            jets.value (z i).re) →
        (∀ i, |(z i).im| ≤ heights.value (z i).re) →
        (∀ i j, ‖(test i).ordinary.value (z i) j -
          realTaylor Q.matchOrder (fun t => ((test i).ordinary.real_reference t j : ℂ)) (z i).re (z i).im‖ ≤
            Q.targetError * |(z i).im| ^ Q.errorOrder) →
        (∀ i, ‖trial i - branchTaylor branch (test i) Q.matchOrder (z i)‖ ≤
          Q.targetError * |(z i).im| ^ Q.errorOrder) →
        ∃ (I : OrdinaryInterpolationFamilyInput S ι) (U : ControlledOrdinaryInterpolants I),
          ∀ i, (I.datum i).anchor = (z i).re ∧
            (U.selected i).test.value (z i) = Fin.append ((test i).ordinary.value (z i)) (trial i) ∧
            ∀ a ≤ Q.lowerOrder, ∀ j,
              realJet a (fun t => ((U.selected i).test.real_reference t j : ℂ)) (z i).re =
                realJet a (fun t => (compositeOldReference (test i) branch t j : ℂ)) (z i).re := by
  obtain ⟨S, select⟩ := comparisonInterpolationScheme Q
  obtain ⟨start, common⟩ := comparisonInterpolationInput S jets heights nonnegative
  refine ⟨S, start, ?_⟩
  intro ι test z trial after nonreal smooth room value small height ordinary unknown
  let data i := comparisonInterpolationDatum (test i) branch Q (z i) (trial i)
    (nonreal i) (smooth i) (room i) (ordinary i) (unknown i)
  have read i := comparisonInterpolationDatum_reads (test i) branch Q (z i) (trial i)
    (nonreal i) (smooth i) (room i) (ordinary i) (unknown i)
  have smallData (i : ι) (a : ℕ) (positive : 0 < a) (ord : a ≤ Q.matchOrder) :
      ‖(data i).jet a‖ ≤ jets.value (data i).anchor := by
    refine (pi_norm_le_iff_of_nonneg (jets.nonnegative _)).mpr fun j => ?_
    have hj := small i a positive ord j
    rw [← (read i).2.2.2 a ord j, Complex.norm_real] at hj
    exact hj
  obtain ⟨I, eqData⟩ := common ι data after
    (fun i => by simpa only [data, comparisonInterpolationDatum, iteratedDeriv_zero] using value i)
    smallData height
  obtain ⟨U⟩ := select ι I
  refine ⟨I, U, fun i => ?_⟩
  have point : interpolationPoint (I.datum i) = z i := by
    rw [eqData]
    exact (read i).1
  have anchor : (I.datum i).anchor = (z i).re := by
    rw [eqData]
    rfl
  have target : (I.datum i).target = Fin.append ((test i).ordinary.value (z i)) (trial i) := by
    rw [eqData]
    rfl
  refine ⟨anchor, ?_, ?_⟩
  · rw [← point, (U.selected i).target, target, point]
  · intro a ha j
    have order : a ≤ Q.matchOrder := by
      have margin := Q.error_margin
      have remainder := Q.matched_remainder
      omega
    rw [← anchor, (U.selected i).lower_jets a ha j, anchor, eqData]
    exact (read i).2.2.2 a order j

#print axioms comparisonTrialInterpolants

end Hilbert16.CleanRoom
