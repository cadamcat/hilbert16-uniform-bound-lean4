import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.CompletedRawTaylorTree
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.CleanedTransitions
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticAdmittedWindow
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEarlierWindow
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListRule
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLiteralReference
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticParentLetters
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyInputs
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyPremises
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticRuleReply
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWindow
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveRepliesAfter
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Calculus.WindowServiceStarts
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OrdinaryPacketPackages.Affine.Words
import Hilbert16.RequestRooms.AngularRooms
/-! # Exact operand demands on the admitted analytic window -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth Hilbert16.InversePackets.DatumEstimates
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation)

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ e, ZeroCoefficientData (A.core e)}

/-- The admitted native window and cleanup at the controls and finite items of
the analytic operands. -/
abbrev LiteralAdmittedMemberWindowAndCleanupIn (H : RegularOperation A B) (V : ServedChart C)
    (room : Fin s → Set (ComplexSpace n)) (U : Set (ComplexSpace n)) : Prop :=
    ∀ {O : PacketRequest m n k b} (Q : PacketRequest m n k b)
      (datum : ∀ e, PacketData (A.core e)) (continuation : ∀ e, RoomComplexPathSupply (A.core e) (datum e))
      (probe prepared : Fin s → PacketRequest m n k b)
      {power : ℝ} (_ : V.power < power) {join : Fin m → ℝ}
      (near : Fin s → Set (ComplexSpace n)) (jets : Fin s → ℕ) (side back lead : Fin s → ℝ)
      (_ : ∀ e, IsOpen (near e)) (_ : ∀ e, Blueprint.complexify b ∈ near e)
      (_ : ∀ e, room e ⊆ ((datum e).plan (prepared e)).working.ordinary.larger ∩ near e)
      (_ : ∀ e, (A.core e).background = V.chart.background)
      (_ : ∀ e, (A.core e).logarithm = V.chart.logarithm)
      (_ : ∀ e, (probe e).Refines ((datum e).plan (prepared e)).working)
      (_ : ∀ e j, 4 * join j ≤ ((datum e).plan (prepared e)).working.maximumJoinEpsilon j)
      (_ : ∀ e, FullForwardData (datum e))
      (_ : ∀ e {κ : Type} {fam : ControlledPacketTests F b
        (((datum e).plan (prepared e)).working.familyAdmission ((datum e).familyReserve (prepared e))
          ((datum e).familyReserve_nonnegative (prepared e))) κ},
        ChartCarries V.chart power fam → (datum e).carrier.Carries fam)
      (_ : ∀ e, RepliesAfterUsing .bounded (datum e) (continuation e) V.mark (prepared e) (probe e)
        (sourceCleanupCut (A.core e) (probe e)) (lead e))
      (_ : ∀ e, 0 ≤ back e)
      (_ : ∀ e, WindowServesStartsAt V.chart V.mark V.order power (near e) (jets e)
        (((datum e).plan (prepared e)).working.familyAdmission ((datum e).familyReserve (prepared e))
          ((datum e).familyReserve_nonnegative (prepared e))) (side e) (back e))
      (_ : ∀ e, ReadsAtMarks V.carrier V.mark (A.core e))
      {span step reserve : ℝ} (reserve0 : 0 ≤ reserve) (_ : 0 < span) (_ : 0 ≤ step)
      (_ : (∑ e, |back e|) ≤ step) (_ : (∑ e, |back e|) < span)
      (_ : (∑ e, (|lead e| + (datum e).familyReserve (prepared e))) < span) (_ : span + step + 1 < reserve)
      (_ : ∀ e, O.backstep + reserve + 1 ≤ (probe e).backstep)
      (_ : ∀ e, (memberDemand H O Q).derivatives ⊆ (probe e).derivatives)
      (_ : ∀ e (t : TransitionRequest m), t ∈ Q.transitions → t.band.val + 1 < m →
        (∃ a ∈ (sourcePrefixTruncation (A.core e).tree t.sign t.band 0 (memberBudget A t)).terms, a < 0) →
        (⟨t.sign, t.band, 0, memberBudget A t⟩ : TransitionRequest m) ∈ (probe e).transitions),
      V.order + 2 ≤ O.taylorOrder → (∑ e, |side e|) ≤ O.minimumSideWeight →
      (∀ j, O.maximumJoinEpsilon j ≤ join j) →
      (∑ e, jets e) ≤ O.jetOrder → (∑ e, jets e) ≤ O.taylorOrder →
      ∀ {ι : Type} (fam : ControlledPacketTests F b O ι), O.ordinary.larger ⊆ U →
        fam.InAngularRooms → V.carrier.Carries fam → AnalyticLiteralReference fam reserve reserve0 →
        AnalyticOperandReadsAt H fam Q

/-- Read the exact analytic member demands from the shared window and cleanup
proof on the ordinary set of the prepared tests.
Source: `04-calculus.tex:40–77,95–109,494–537,540–605,795–855`. -/
theorem literalAdmittedMemberWindowAndCleanup_of_window (H : RegularOperation A B) (V : ServedChart C)
    (room : Fin s → Set (ComplexSpace n)) {U : Set (ComplexSpace n)}
    (useWindow : LiteralAdmittedWindowAndCleanupIn H V room U) : LiteralAdmittedMemberWindowAndCleanupIn H V room U := by
  intro O Q datum continuation probe prepared power powerFit join near jets side back lead opened contains roomFit
    background logarithm into angles full onChart reply back0 service reads span step reserve
    reserve0 span0 step0 backStep backEarly leadEarly enough time words scope orders sideFit joinFit jetFit
    taylorFit ι fam fit angular carried P E₀ Em bounds aligned canonical
  let R := (memberDemand H O Q).withBackstep (O.backstep + reserve + 1) (by
    change O.backstep ≤ O.backstep + reserve + 1
    linarith only [reserve0])
  have shorter : O.backstep + reserve < R.backstep := lt_add_of_pos_right _ zero_lt_one
  have wordCover (w : List (ComplexDerivativeSlot (n + k))) (hw : w.length ≤ Q.derivatives.sup List.length) :
      w ∈ R.derivatives := OrdinaryPacketPackages.mem_wordsUpTo.mpr hw
  have memberAngular : (memberFamily H fam Q).InAngularRooms :=
    angular.elim fun p h => ⟨p, h.1, fun i => h.2 i⟩
  have memberCarried : V.carrier.Carries (memberFamily H fam Q) :=
    ⟨carried.tuned, carried.side_power, carried.references, carried.taylor⟩
  obtain ⟨window, cuts⟩ :=
    useWindow (R := R)
      datum continuation probe prepared powerFit near jets side back lead
      opened contains roomFit background logarithm into time words angles full onChart reply back0 service reads
      reserve0 span0 step0 backStep backEarly leadEarly enough (Q.derivatives.sup List.length) wordCover
      (O := memberDemand H O Q) orders sideFit joinFit jetFit taylorFit shorter
      Finset.Subset.rfl (memberFamily H fam Q) fit memberAngular memberCarried (P.withItems _)
      E₀ Em bounds aligned
  refine ⟨window, ?_⟩
  intro t ht next e terms negative
  let step : TransitionRequest m := ⟨t.sign, t.band, 0, memberBudget A t⟩
  have hstep : step ∈ (memberDemand H O Q).transitions :=
    memberDemand_transitions H O Q ht (zero_mem_memberTransitions t)
  have cut := canonical e step hstep
  obtain ⟨M, far, M0, rates, read⟩ := cuts e step hstep next rfl (scope e t ht next negative) cut
  refine ⟨M, far, M0, rates, ?_⟩
  change Cleanup.CleanedTransition (memberFamily H fam Q) (fun i => Em i e) step
    (sourcePrefixTruncation (A.core e).tree step.sign step.band step.prefixValues step.budget).terms M far
  rw [← cut]
  exact read

/-- Read the exact member demands with compact containment of the caller's
ordinary box in the common argument domain.
Source: `04-calculus.tex:46–77,494–537,540–605,795–855`. -/
theorem literalAdmittedMemberWindowAndCleanup_of_compactRoom (H : RegularOperation A B) (V : ServedChart C)
    (room : Fin s → Set (ComplexSpace n)) (caller : OrdinaryRoom n b) (openRoom : ∀ e, IsOpen (room e))
    (callerFit : closure caller.larger ⊆
      (⋂ e, room e) ∩ {z | (fun j => (z j).re) ∈ V.chart.ordinaryDomain})
    (admitted : caller.larger ⊆ Metric.closedBall (Blueprint.complexify b) (admissionRadius H))
    {S : FlagSequence F} (sat : Saturated S) : LiteralAdmittedMemberWindowAndCleanupIn H V room caller.larger := by
  intro O
  exact literalAdmittedMemberWindowAndCleanup_of_window H V room (U := caller.larger)
    (fun {R} => literalAdmittedWindowAndCleanup_of_compactRoom H V room caller openRoom callerFit admitted sat (R := R))
    (O := O)

#print axioms literalAdmittedMemberWindowAndCleanup_of_window
#print axioms literalAdmittedMemberWindowAndCleanup_of_compactRoom

end Hilbert16.CleanRoom.PositiveAnalytic
