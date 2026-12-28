import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularFiniteContourSchedule
import Hilbert16.CleanRoom.Calculus.AngularFramedNestedChild
import Hilbert16.CleanRoom.Calculus.AngularPreparedChildDonor
import Hilbert16.CleanRoom.Calculus.AngularPreparedChildSelection
import Hilbert16.CleanRoom.Calculus.AngularSelectedCutoffReply
import Hilbert16.CleanRoom.Calculus.AngularWorkingPrefixState
import Hilbert16.CleanRoom.Calculus.ReservedPreparedWordValues
import Hilbert16.CleanRoom.Calculus.TerminalRequestSchedule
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
/-! # The finite earlier-child pass at a prepared prefix

The numerical data are selected in increasing child order. On any
admitted family, the estimates already obtained persist after taking
the next cofinal tail. Source: 03-separation.tex:1053–1115,1211–1265.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.Separation Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ}

set_option maxHeartbeats 6000000 in
/-- At one band, prepare all earlier raw labels before reading any
family at the parent contour. -/
theorem exists_workingEarlier_of_recordedSelections
    (V : ServedChart C) (near : Set (ComplexSpace n)) (D : PacketData C)
    (P : PreparedScalarAnswers V.carrier C growth)
    (tails : TrackedCertificatesOnTails V near D growth) (regime : PacketRegimeWitness C)
    (cutoffs : ∀ a angles, P.PreciseAtWithCutoffs a angles 0 0)
    (parent : P.Answer) (p : Fin m) (ell : Space m) (target : ℝ) (hp : p.val + 1 < m)
    (O : OrdinaryRoom n b) (room : O.larger ⊆ (P.working parent).ordinary.larger)
    (eps extra : Fin m → ℝ) (eps0 : ∀ j, 0 < eps j) (extra0 : ∀ j, 0 < extra j)
    (epsBound : ∀ j ∈ (P.working parent).retainedJoins, eps j ≤ (P.working parent).maximumJoinEpsilon j)
    (joins : (P.working parent).retainedJoins = Finset.univ.filter (· < p))
    (old side power : ℝ) (old0 : 0 ≤ old) (powerLow : 2 < power) (powerHigh : power ≤ V.power)
    (selected : ∀ c ∈ earlierChildSet C p ell target,
      PreparedPhaseSelection P parent (childRequestAt C (P.working parent) p ell c 1 one_pos))
    (recorded : ∀ c (hc : c ∈ earlierChildSet C p ell target),
      RecordedCutoffContinuation V near D P (selected c hc).answer)
    (zero : ∀ c ∈ earlierChildSet C p ell target, ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c)) :
    let R := P.working parent
    ∃ number : ∀ c ∈ earlierChildSet C p ell target, EarlierUpgradeNumbers,
      ∀ Q : TerminalWorkingPrefix D p ell,
        WindowWorkingPrefixWithCharges V near growth O R old side power 0 eps Q →
        ∃ (N : ℕ) (Q' : TerminalWorkingPrefix D p ell) (U : WorkingEarlierUpgrades Q' target),
          WorkingPrefixTail Q Q' N ∧ WindowWorkingPrefixWithCharges V near growth O R old side power 0 eps Q' ∧
          ∀ c (hc : c ∈ earlierChildSet C p ell target), (number c hc).PaysWorking (U c hc) := by
  classical
  dsimp only
  let R := P.working parent
  let ready : TerminalWorkingPrefix D p ell → Prop := WindowWorkingPrefixWithCharges V near growth O R old side power 0 eps
  have before (j : Fin m) (held : j ∈ R.retainedJoins) : j < p := by
    rw [joins] at held
    exact (Finset.mem_filter.mp held).2
  have down (i j : Fin m) (order : i ≤ j) (held : j ∈ R.retainedJoins) : i ∈ R.retainedJoins := by
    rw [joins]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, order.trans_lt (before j held)⟩
  refine exists_working_earlierUpgrades_with_numbers target ready ?_
  intro c hc prior
  let number (t : ℝ) : EarlierUpgradeNumbers :=
    if covered : t ∈ earlierChildSet C p ell c then prior t covered else ⟨1, 1, 0, one_pos, one_pos⟩
  have fresh : p ∉ R.retainedJoins := fun h => lt_irrefl p (before p h)
  let chosen := selected c hc
  obtain ⟨B, answer, _⟩ := PreparedPhaseSelection.exists_childContourOn V near D P parent p ell c hp chosen
    (cutoffs chosen.answer) eps extra eps0 extra0 epsBound fresh number
  obtain ⟨measured, _, _, _, _, donor⟩ := B.exists_workingDonor
    (answer.symm ▸ recorded c hc) tails regime (zero c hc) O room down
    old side power old0 powerLow powerHigh
  refine ⟨measured, fun Q state U paid => ?_⟩
  have earlier (t : ℝ) (ht : t ∈ earlierChildSet C p ell c) : (number t).PaysWorking (U t ht) := by
    simpa only [number, dite_eq_left ht] using paid t ht
  obtain ⟨N, M, Q', _, _, upgrade, tail, _, kept, estimates, _, _⟩ := donor Q state U earlier
  exact ⟨M + N, Q', upgrade, tail, kept, estimates⟩

set_option maxHeartbeats 6000000 in
/-- At one band, prepare all earlier raw labels before reading any
family at the parent contour. -/
theorem PreparedWindowWordFrame.exists_workingEarlierAtSelectedCutoffs
    (P : PreparedWindowWordFrame C growth)
    (cutoffs : ∀ a angles, P.answers.PreciseAtWithCutoffs a angles 0 0)
    (parent : P.answers.Answer) (p : Fin m) (ell : Space m) (target : ℝ) (hp : p.val + 1 < m)
    (O : OrdinaryRoom n b) (room : O.larger ⊆ (P.answers.working parent).ordinary.larger)
    (eps extra : Fin m → ℝ) (eps0 : ∀ j, 0 < eps j) (extra0 : ∀ j, 0 < extra j)
    (epsBound : ∀ j ∈ (P.answers.working parent).retainedJoins, eps j ≤ (P.answers.working parent).maximumJoinEpsilon j)
    (joins : (P.answers.working parent).retainedJoins = Finset.univ.filter (· < p))
    (old side power : ℝ) (old0 : 0 ≤ old) (powerLow : 2 < power) (powerHigh : power ≤ P.chart.power)
    (selected : ∀ c ∈ earlierChildSet C p ell target,
      PreparedPhaseSelection P.answers parent (childRequestAt C (P.answers.working parent) p ell c 1 one_pos))
    (zero : ∀ c ∈ earlierChildSet C p ell target, ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c)) :
    let R := P.answers.working parent
    ∃ number : ∀ c ∈ earlierChildSet C p ell target, EarlierUpgradeNumbers,
      ∀ Q : TerminalWorkingPrefix P.datum p ell,
        WindowWorkingPrefixWithCharges P.chart P.near growth O R old side power 0 eps Q →
        ∃ (N : ℕ) (Q' : TerminalWorkingPrefix P.datum p ell) (U : WorkingEarlierUpgrades Q' target),
          WorkingPrefixTail Q Q' N ∧ WindowWorkingPrefixWithCharges P.chart P.near growth O R old side power 0 eps Q' ∧
          ∀ c (hc : c ∈ earlierChildSet C p ell target), (number c hc).PaysWorking (U c hc) := by
  exact exists_workingEarlier_of_recordedSelections P.chart P.near P.datum P.answers
    (PreparedWindowWordFrame.trackedCertificatesOnTails P) P.regime cutoffs parent p ell target hp O room eps extra eps0 extra0 epsBound joins
    old side power old0 powerLow powerHigh selected
    (fun c hc => PreparedWindowWordFrame.recordedCutoffContinuation P (selected c hc).answer (selected c hc).phase) zero

set_option maxHeartbeats 6000000 in
/-- At one band, prepare all earlier raw labels before reading any
family at the parent contour. -/
theorem PreparedWindowWordFrame.exists_workingEarlierAtCutoffs
    (P : PreparedWindowWordFrame C growth)
    (cutoffs : ∀ a angles, P.answers.PreciseAtWithCutoffs a angles 0 0)
    (parent : P.answers.Answer) (p : Fin m) (ell : Space m) (target : ℝ) (hp : p.val + 1 < m)
    (O : OrdinaryRoom n b) (room : O.larger ⊆ (P.answers.working parent).ordinary.larger)
    (eps extra : Fin m → ℝ) (eps0 : ∀ j, 0 < eps j) (extra0 : ∀ j, 0 < extra j)
    (epsBound : ∀ j ∈ (P.answers.working parent).retainedJoins, eps j ≤ (P.answers.working parent).maximumJoinEpsilon j)
    (joins : (P.answers.working parent).retainedJoins = Finset.univ.filter (· < p))
    (old side power : ℝ) (old0 : 0 ≤ old) (powerLow : 2 < power) (powerHigh : power ≤ P.chart.power)
    (fits : ∀ c ∈ earlierChildSet C p ell target, OrdinaryRoomFits C (P.answers.working parent)
      (childRequestAt C (P.answers.working parent) p ell c 1 one_pos))
    (zero : ∀ c ∈ earlierChildSet C p ell target, ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c)) :
    let R := P.answers.working parent
    ∃ number : ∀ c ∈ earlierChildSet C p ell target, EarlierUpgradeNumbers,
      ∀ Q : TerminalWorkingPrefix P.datum p ell,
        WindowWorkingPrefixWithCharges P.chart P.near growth O R old side power 0 eps Q →
        ∃ (N : ℕ) (Q' : TerminalWorkingPrefix P.datum p ell) (U : WorkingEarlierUpgrades Q' target),
          WorkingPrefixTail Q Q' N ∧ WindowWorkingPrefixWithCharges P.chart P.near growth O R old side power 0 eps Q' ∧
          ∀ c (hc : c ∈ earlierChildSet C p ell target), (number c hc).PaysWorking (U c hc) := by
  let R := P.answers.working parent
  have before (j : Fin m) (held : j ∈ R.retainedJoins) : j < p := by
    rw [joins] at held
    exact (Finset.mem_filter.mp held).2
  have chooseAt (c : ℝ) (hc : c ∈ earlierChildSet C p ell target) :
      Nonempty (PreparedPhaseSelection P.answers parent (childRequestAt C R p ell c 1 one_pos)) := by
    let ask := childRequestAt C R p ell c 1 one_pos
    have same : R.withRoom ask.ordinary = R := by
      change R.withRoom R.ordinary = R
      cases R
      rfl
    apply P.answers.exists_phaseSelection parent ask (childRequestAt_extension R p ell before c 1 one_pos)
    rw [same]
    exact fits c hc
  exact PreparedWindowWordFrame.exists_workingEarlierAtSelectedCutoffs P cutoffs parent p ell target hp O room
    eps extra eps0 extra0 epsBound joins old side power old0 powerLow powerHigh
    (fun c hc => Classical.choice (chooseAt c hc)) zero

#print axioms exists_workingEarlier_of_recordedSelections
#print axioms PreparedWindowWordFrame.exists_workingEarlierAtSelectedCutoffs
#print axioms PreparedWindowWordFrame.exists_workingEarlierAtCutoffs

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
