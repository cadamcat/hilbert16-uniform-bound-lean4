import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularChildDemandAtContours
import Hilbert16.CleanRoom.Calculus.AngularFramedNestedChild
import Hilbert16.CleanRoom.Calculus.AngularFramedNestedDonor
import Hilbert16.CleanRoom.Calculus.AngularPreparedChildSelection
import Hilbert16.CleanRoom.Calculus.AngularPreparedSelectedSeam
import Hilbert16.CleanRoom.Calculus.AngularWorkingPrefixState
import Hilbert16.CleanRoom.Calculus.NumberChainRates
import Hilbert16.CleanRoom.Calculus.NumberEarlierUpgrades
import Hilbert16.CleanRoom.Calculus.NumberIsolationRate
import Hilbert16.CleanRoom.Calculus.NumberWeightedUpgradeBound
import Hilbert16.CleanRoom.Calculus.PositiveJointPremises
import Hilbert16.CleanRoom.Calculus.ReservedPreparedWordValues
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.TerminalWorkingTail
import Hilbert16.CleanRoom.Calculus.ZeroLeafCofinalReach
import Hilbert16.CleanRoom.Calculus.ZeroLeafEarlierNumbers
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingEarlierNumbers
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.CutoffEnvelope
/-! # The donor of a selected finite sibling

All preceding children are paid at their own contours. The entering
seam supplies the numerical precision for a selected zero subtree.
Source: 03-separation.tex:1053–1115,1211–1265,1357–1427;
04-calculus.tex:504–534.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.Separation Cleanup
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

variable {G : PacketRequest m n k b → ℝ} {P : PreparedWindowWordFrame C G}
  {R : PacketRequest m n k b} {p : Fin m} {ell : Space m} {a : ℝ} {hp : p.val + 1 < m}
  {eps : Fin m → ℝ} {numbers : ℝ → EarlierUpgradeNumbers}

set_option maxHeartbeats 6000000 in
/-- Read the donor at the chosen contour, using only the numerical
precision of its fresh seam. Neither the old family nor the old
sources are required to have a common positive lower bound. -/
theorem PreparedChildContourOn.exists_workingDonor
    {V : ServedChart C} {near : Set (ComplexSpace n)} {D : PacketData C}
    {answers : PreparedScalarAnswers V.carrier C G}
    (B : PreparedChildContourOn V near D answers R p ell a hp eps numbers)
    (recorded : RecordedCutoffContinuation V near D answers B.answer)
    (tails : TrackedCertificatesOnTails V near D G) (regime : PacketRegimeWitness C)
    (zero : ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) a))
    (O : OrdinaryRoom n b) (room : O.larger ⊆ R.ordinary.larger)
    (closed : ∀ i j : Fin m, i ≤ j → j ∈ R.retainedJoins → i ∈ R.retainedJoins)
    (old side power : ℝ) (old0 : 0 ≤ old) (powerLow : 2 < power) (powerHigh : power ≤ V.power) :
    ∃ (next : EarlierUpgradeNumbers) (shift weight : ℝ), 0 ≤ shift ∧ 0 ≤ next.clock ∧
      ∀ Q : TerminalWorkingPrefix D p ell,
        WindowWorkingPrefixWithCharges V near G O R old side power 0 eps Q →
        ∀ U : WorkingEarlierUpgrades Q a,
          (∀ c (hc : c ∈ earlierChildSet C p ell a), (numbers c).PaysWorking (U c hc)) →
          ∃ (N M : ℕ) (Q' : TerminalWorkingPrefix D p ell)
            (donor T : TerminalWorkingPrefix D ⟨p.val + 1, hp⟩ (Function.update ell p a))
            (upgrade : WorkingChildUpgrade Q' a),
            WorkingPrefixTail Q Q' (M + N) ∧ WorkingPrefixTail donor T M ∧
            WindowWorkingPrefixWithCharges V near G O R old side power 0 eps Q' ∧
            next.PaysWorking upgrade ∧ CofinalRoomAdvance Q.source donor.source N shift ∧
            ∀ i, (upgrade.upgrade i).contourHistory = T.source.history i ∧ p < (upgrade.upgrade i).contourLevel ∧
              (upgrade.upgrade i).selected.geometry.sideWeight = weight ∧ power ≤ (upgrade.upgrade i).selected.geometry.sidePower := by
  obtain ⟨e, e0, minimum⟩ := exists_pos_le_on (Set.finite_univ (α := Fin m)) B.angle (fun j _ => B.positive j)
  obtain ⟨acoef, acoef0, coefficient⟩ := exists_positive_coefficient_lower F.coefficient
  let σ := (min (isolationRate a (B.angle p) B.gap B.precision / 2) 1) ^ 2
  have σ0 : 0 < σ := pow_pos (lt_min (half_pos (isolationRate_pos (B.positive p) B.gap_positive B.precision_positive)) one_pos) _
  have σ1 : σ ≤ 1 := pow_le_one₀ (lt_min (half_pos (isolationRate_pos (B.positive p) B.gap_positive B.precision_positive))
    one_pos).le (min_le_right _ _)
  let sumAngles := ∑ j, B.angle j
  let sumCoefficients := ∑ r, ∑ l, |F.coefficient r l|
  let rate := weightedUpgradeRate m σ e (3 * (Real.exp 1 + 1)) 6 acoef sumCoefficients sumAngles
  have rate0 : 0 < rate := weightedUpgradeRate_pos m σ0 e0 (by positivity) acoef0
    (Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun l _ => abs_nonneg _) (Finset.sum_nonneg fun j _ => (B.positive j).le)
  obtain ⟨shift, clock, weight, shift0, _, step⟩ := exists_nestedCutoffDonor_of_recordedContinuation V near D answers
    B.answer recorded tails regime B.backstep p ell a hp zero B.angle B.positive B.cap power (side + 1)
    powerLow powerHigh B.small B.lead_nonnegative old0 one_pos B.seam
    (childRequestAtNamed_refinesExceptAngles B.demands.exceptAngles) B.demands.exceptAngles B.window B.joins B.cutoff
    e σ sumAngles acoef e0 σ0 σ1 acoef0 coefficient (fun j _ => minimum j (Set.mem_univ _)) le_rfl le_rfl
  refine ⟨⟨rate, e, max 0 clock, rate0, e0⟩, shift, weight, shift0, le_max_left _ _, ?_⟩
  intro Q state U paid
  have siblings : SelectedEarlierReady (earlierChildSet_finite C p ell a).toFinset numbers Q := by
    classical
    refine ⟨fun c hc => U c ((Set.Finite.mem_toFinset _).mp hc), fun c hc => paid c _⟩
  have fit : O.larger ⊆ (answers.admission B.answer).ordinary.larger := room.trans B.room
  obtain ⟨N, M, Q', donor, T, upgrade, tail, donorTail, kept, precision, angle, time, advance, geometry⟩ :=
    step Q O side eps state fit siblings (fun i j order hj => state.request.symm ▸ closed i j order (state.request ▸ hj))
      (fun j hj => B.retained j (state.request ▸ hj)) (fun j hj => B.narrowed j (fun h => hj (state.request.symm ▸ h))) le_rfl
  exact ⟨N, M, Q', donor, T, upgrade, tail, donorTail, kept, ⟨precision, angle, time.trans (le_max_right _ _)⟩, advance, geometry⟩

set_option maxHeartbeats 6000000 in
/-- Read the donor at the chosen contour, using only the numerical
precision of its fresh seam. Neither the old family nor the old
sources are required to have a common positive lower bound. -/
theorem PreparedChildContour.exists_workingDonor
    (B : PreparedChildContour P R p ell a hp eps numbers)
    (zero : ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) a))
    (O : OrdinaryRoom n b) (room : O.larger ⊆ R.ordinary.larger)
    (closed : ∀ i j : Fin m, i ≤ j → j ∈ R.retainedJoins → i ∈ R.retainedJoins)
    (old side power : ℝ) (old0 : 0 ≤ old) (powerLow : 2 < power) (powerHigh : power ≤ P.chart.power) :
    ∃ (next : EarlierUpgradeNumbers) (shift weight : ℝ), 0 ≤ shift ∧ 0 ≤ next.clock ∧
      ∀ Q : TerminalWorkingPrefix P.datum p ell,
        WindowWorkingPrefixWithCharges P.chart P.near G O R old side power 0 eps Q →
        ∀ U : WorkingEarlierUpgrades Q a,
          (∀ c (hc : c ∈ earlierChildSet C p ell a), (numbers c).PaysWorking (U c hc)) →
          ∃ (N M : ℕ) (Q' : TerminalWorkingPrefix P.datum p ell)
            (donor T : TerminalWorkingPrefix P.datum ⟨p.val + 1, hp⟩ (Function.update ell p a))
            (upgrade : WorkingChildUpgrade Q' a),
            WorkingPrefixTail Q Q' (M + N) ∧ WorkingPrefixTail donor T M ∧
            WindowWorkingPrefixWithCharges P.chart P.near G O R old side power 0 eps Q' ∧
            next.PaysWorking upgrade ∧ CofinalRoomAdvance Q.source donor.source N shift ∧
            ∀ i, (upgrade.upgrade i).contourHistory = T.source.history i ∧ p < (upgrade.upgrade i).contourLevel ∧
              (upgrade.upgrade i).selected.geometry.sideWeight = weight ∧ power ≤ (upgrade.upgrade i).selected.geometry.sidePower := by
  exact PreparedChildContourOn.exists_workingDonor B
    (PreparedWindowWordFrame.recordedCutoffContinuation P B.answer B.phase) (PreparedWindowWordFrame.trackedCertificatesOnTails P) P.regime
    zero O room closed old side power old0 powerLow powerHigh

#print axioms PreparedChildContourOn.exists_workingDonor
#print axioms PreparedChildContour.exists_workingDonor

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
