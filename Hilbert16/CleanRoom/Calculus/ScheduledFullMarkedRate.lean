import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularMarkedCarriage
import Hilbert16.CleanRoom.Calculus.AngularMarkedScheduleData
import Hilbert16.CleanRoom.Calculus.AngularNativeMarkedData
import Hilbert16.CleanRoom.Calculus.AngularNativeScheduleData
import Hilbert16.CleanRoom.Calculus.AngularNegativeLabelThroughMarks
import Hilbert16.CleanRoom.Calculus.AngularPreparedRetainedSeam
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.ChartCarriedPlans
import Hilbert16.CleanRoom.Calculus.InnerPowerPlacement
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.NonnegativeWindowCleanup
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveCoreGrown
import Hilbert16.CleanRoom.Calculus.PositiveCoreMark
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveJointPremises
import Hilbert16.CleanRoom.Calculus.PositiveNegativeAfter
import Hilbert16.CleanRoom.Calculus.PositiveNegativeJetsParts
import Hilbert16.CleanRoom.Calculus.PositiveNegativeNormal
import Hilbert16.CleanRoom.Calculus.PositiveNegativeWordBounds
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.PreparedNegativePrefixValues
import Hilbert16.CleanRoom.Calculus.PreparedNegativeRate
import Hilbert16.CleanRoom.Calculus.PreparedRetainedReplyInputs
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ReservedLabelEstimate
import Hilbert16.CleanRoom.Calculus.RetainedDerivativeChain
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.RetainedWordFrame
import Hilbert16.CleanRoom.Calculus.ScheduledChartInduction
import Hilbert16.CleanRoom.Calculus.ScheduledMarkedNativeHistories
import Hilbert16.CleanRoom.Calculus.ScheduledMarkedRead
import Hilbert16.CleanRoom.Calculus.ScheduledWordData
import Hilbert16.CleanRoom.Calculus.SelectedSharedPreparedList
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.CleanRoom.Calculus.WindowWorkingLabelValue
import Hilbert16.CleanRoom.Calculus.WindowWorkingNegativeConfiguration
import Hilbert16.CleanRoom.Calculus.WindowWorkingWordValueReads
import Hilbert16.CleanRoom.Calculus.WordSymbolBounds
import Hilbert16.CleanRoom.Calculus.WordSymbolDemands
import Hilbert16.CleanRoom.Calculus.ZeroLeafLabelRoomChoice
import Hilbert16.CleanRoom.Calculus.ZeroLeafPreparedWordTests
import Hilbert16.CleanRoom.Calculus.ZeroLeafWordLabelRequest
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawPositiveAngularReplies
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OwningSymbols.SymbolDemand
import Hilbert16.PacketCalculus.RawPrefixFibers
/-! # The selected negative rate for the equation comparison

The full marked record gives the actual finite schedules on each
retained word. In this application the seed power follows directly
from the chart carrier. The transported flag seed has the same
determination, independently of numerical loss bounds on the
response. Hence the rate on these marked inputs is uniform before
the response's cutoff floor is read.
Source: `03-separation.tex:1053–1115,1211–1255,1335–1354`;
`04-calculus.tex:42–77,407–432,494–537,675–687,795–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus Hilbert16.InversePackets.DatumEstimates
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.ReserveDraft Hilbert16.CleanRoom.Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {V : ServedChart K} {D : PacketData C}
  {S : RoomComplexPathSupply C D}

private abbrev Word (d N : ℕ) := {w : List (ComplexDerivativeSlot d) // w.length ≤ N}

set_option maxHeartbeats 6500000 in
private theorem rate_of_stored_labels (hm : 0 < m)
    (limit : D.carrier.sidePower ≤ V.power)
    (labels : ∀ (positive : C.tree.array.IsPositive) (N : ℕ),
      let Dc := retainedChain hm C D positive
      ∀ (w : Word (n + k) N) (label : ReadNegativeChild Dc N w.val),
        ∃ (U : Set (ComplexSpace n)) (jets : ℕ) (sideFloor : ℝ) (ceil : Fin m → ℝ)
          (lead angle weight decay : ℝ),
          IsOpen U ∧ Blueprint.complexify b ∈ U ∧ (∀ j, 0 < ceil j) ∧ 0 ≤ lead ∧ 0 < angle ∧ 0 < decay ∧
          WindowNegativeLabelValuesFromWhere V.mark U jets sideFloor ceil lead angle weight (min V.power 4) decay
            label.sign label.band label.coefficients (C := Dc.packet w.val)
              (NegativeLabelMarkedAdmission (C := Dc.packet w.val) V.power)) :
    NegativeRateBelowLastAfter D S V.mark := by
  classical
  refine negativeRateBelowLastAfter_of_wordValues hm ?_
  intro positive _ N
  let Dc := retainedChain hm C D positive
  let Wd := Word (n + k) N
  let _ : Fintype Wd := (List.finite_length_le (ComplexDerivativeSlot (n + k)) N).fintype
  let power := min V.power 4
  have power4 : power ≤ 4 := min_le_right _ _
  let admission (w : Wd) {W : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b W ι)
      (lift : ι → Bool → Fin m → Tag) := NegativeLabelMarkedAdmission (C := Dc.packet w.val) V.power A lift
  let maps (w : Wd) := JointGrowth.wordEvaluationMap hm C D w.val
  have mapsPrepare (w : Wd) (R : PacketRequest m n k b) :
      (maps w).prepare R = wordPrepared hm C D w.val R :=
    JointGrowth.wordEvaluationMap_prepare hm C D w.val R
  have samePreparation (w : Wd) (R R' : PacketRequest m n k b) (same : R.SameBeforeCeiling R') :
      ((maps w).prepare R).SameBeforeCeiling ((maps w).prepare R') := by
    rw [mapsPrepare, mapsPrepare]
    exact wordPrepared_sameBeforeCeiling hm C D w.val R R' same
  obtain ⟨U, J, side, ceil, lead, angle, weight, rate, openU, memU, ceil0, lead0, angle0, rate0, read⟩ :=
    exists_window_word_values_along_from_admitted_maps D Dc V.mark power N maps samePreparation admission (labels positive N)
  obtain ⟨angleCap, angleCap0, smallCeil⟩ := exists_pos_le_on (Set.finite_univ (α := Fin m)) ceil (fun j _ => ceil0 j)
  let small := min angleCap (angle / 2)
  let E := (Finset.univ : Finset Wd).toList.map (fun w => (maps w).prepare (wordLabelRequest Dc N w.val))
  refine ⟨E, J, U, lead, rate, small, max side weight, openU, memU,
    lead0, rate0, lt_min angleCap0 (half_pos angle0), ?_⟩
  intro room words c length jet taylor fit sideW angles demands _ marked bounded
  have powers (i : c.ι) : (c.A.test i).geometry.sidePower ≤ V.power := (c.carried.side_power i).trans limit
  have carried (w : Wd) : admission w c.A (fun i => (c.seed i).lift) := by
    let cut := retainedWordRestriction hm C D w.val
    let seed (i : c.ι) := PacketFlagEvaluation.onSameDetermination cut.background.symm
      cut.logarithm.symm (c.seed i)
    exact ⟨powers, seed, fun _ => rfl⟩
  obtain ⟨controls, inControls⟩ := bounded
  have work (j : Fin m) : (D.plan c.Q).working.maximumJoinEpsilon j ≤ small := by
    by_cases kept : j ∈ c.request'.retainedJoins
    · exact (c.working.2.2.2.2.2.1 j).trans (angles.1 j kept)
    · exact angles.2 j kept
  have smallAngles (i : c.ι) (j : Fin m) : 2 * (c.O.family.test i).geometry.epsilon j ≤ angle := by
    have bound := (c.epsilon_le_of_anglesBelow angles i j).trans (min_le_right _ _)
    linarith
  have weightLe (i : c.ι) : weight ≤ (c.O.family.test i).geometry.sideWeight :=
    ((le_max_right _ _).trans sideW).trans (c.O.family.test i).side_weight_guard
  have powerLe (i : c.ι) : (c.O.family.test i).geometry.sidePower ≤ power := by
    rw [c.O.side_power i]
    exact le_min (powers i) (c.A.test i).geometry.sidePower_upper
  have asks (w : Wd) : DemandsIn ((maps w).prepare (wordLabelRequest Dc N w.val)) (D.plan c.Q).working :=
    demands _ (List.mem_map.mpr ⟨w, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩)
  exact c.negativeValuesAtOn_of_workingWords Dc power4 smallAngles weightLe powerLe
    (read (D.plan c.Q).working jet taylor ((le_max_left _ _).trans sideW)
      (fun j => (work j).trans ((min_le_left _ _).trans (smallCeil j (Set.mem_univ _))))
      fit asks c.ι c.A c.seed controls inControls carried marked c.O _ length)

set_option maxHeartbeats 6500000 in
theorem PreparedMarkedRead.comparisonRate (marked : PreparedMarkedRead V D S) (hm : 0 < m) :
    NegativeRateBelowLastAfter D S V.mark := by
  obtain ⟨power, M, inside, scheduled⟩ := marked.2.2.2.2.2.2.2 hm
  refine rate_of_stored_labels hm power ?_
  intro positive N Dc w label
  let word := retainedPreparedMember hm D M w.val
  let chart := retainedMarkedScheduleChart M inside hm D w.val
  have core : (word.atoms word.selected).core = Dc.packet w.val := word.core
  have regime : PacketRegimeWitness (word.atoms word.selected).core :=
    core.symm ▸ (retainedWordPacket hm C D w.val).2.regime
  have positiveWord : (word.atoms word.selected).core.tree.array.IsPositive := core.symm ▸ Dc.positive w.val
  have reachable : reachableRawPrefix (word.atoms word.selected).core.tree label.sign
      (Nat.succ_le_of_lt label.band.isLt) label.coefficients := core.symm ▸ label.reachable
  have store := scheduled w.val label.sign label.band label.nonterminal label.coefficients reachable label.negative
  obtain ⟨U, jets, sideFloor, cap, lead, angle, weight, decay, openU, memU, cap0, lead0, angle0, decay0, values⟩ :=
    word.answers.exists_negativeLabelValues_of_certifiedSchedule word.shapes word.selected chart rfl rfl rfl regime
      positiveWord label.sign label.band label.nonterminal label.coefficients store
      (min V.power 4) (lt_min V.room (by norm_num)) (min_le_left _ _)
  change WindowNegativeLabelValuesFromWhere V.mark U jets sideFloor cap lead angle weight (min V.power 4) decay
    label.sign label.band label.coefficients (C := (word.atoms word.selected).core)
    (NegativeLabelMarkedAdmission (C := (word.atoms word.selected).core) V.power) at values
  rw [core] at values
  exact ⟨U, jets, sideFloor, cap, lead, angle, weight, decay, openU, memU, cap0, lead0, angle0, decay0, values⟩

set_option maxHeartbeats 6500000 in
theorem ScheduledMarkedRead.comparisonRate (marked : ScheduledMarkedRead V D S) (hm : 0 < m) :
    NegativeRateBelowLastAfter D S V.mark := by
  obtain ⟨power, M, inside, _, scheduled⟩ := marked.2.2.2.2.2.2.2 hm
  refine rate_of_stored_labels hm power ?_
  intro positive N Dc w label
  let word := scheduledWordData hm D M w.val
  let chart := scheduledWordChart M inside hm D w.val
  have core : (word.atoms word.selected).core = Dc.packet w.val := word.core
  have regime : PacketRegimeWitness (word.atoms word.selected).core :=
    core.symm ▸ (retainedWordPacket hm C D w.val).2.regime
  have positiveWord : (word.atoms word.selected).core.tree.array.IsPositive := core.symm ▸ Dc.positive w.val
  have reachable : reachableRawPrefix (word.atoms word.selected).core.tree label.sign
      (Nat.succ_le_of_lt label.band.isLt) label.coefficients := core.symm ▸ label.reachable
  have store := scheduled w.val label.sign label.band label.nonterminal label.coefficients reachable label.negative
  obtain ⟨U, jets, sideFloor, cap, lead, angle, weight, decay, openU, memU, cap0, lead0, angle0, decay0, values⟩ :=
    word.answers.exists_negativeLabelValues_of_scheduledHistory word.shapes word.selected chart rfl rfl rfl regime
      positiveWord label.sign label.band label.nonterminal label.coefficients store
      (min V.power 4) (lt_min V.room (by norm_num)) (min_le_left _ _)
  change WindowNegativeLabelValuesFromWhere V.mark U jets sideFloor cap lead angle weight (min V.power 4) decay
    label.sign label.band label.coefficients (C := (word.atoms word.selected).core)
    (NegativeLabelMarkedAdmission (C := (word.atoms word.selected).core) V.power) at values
  rw [core] at values
  exact ⟨U, jets, sideFloor, cap, lead, angle, weight, decay, openU, memU, cap0, lead0, angle0, decay0, values⟩

theorem PreparedCleanupAt.comparisonRate (clean : PreparedCleanupAt V D S) :
    NegativeRateBelowLastAfter D S V.mark := by
  have hm := (Nat.zero_le _).trans_lt C.firstBand.isLt
  rcases clean with nonnegative | marked | scheduled
  · exact negativeRateBelowLastAfter_of_nonnegativeChildren nonnegative
  · exact marked.comparisonRate hm
  · exact scheduled.comparisonRate hm

#print axioms PreparedMarkedRead.comparisonRate
#print axioms ScheduledMarkedRead.comparisonRate
#print axioms PreparedCleanupAt.comparisonRate

end Hilbert16.CleanRoom.Route
