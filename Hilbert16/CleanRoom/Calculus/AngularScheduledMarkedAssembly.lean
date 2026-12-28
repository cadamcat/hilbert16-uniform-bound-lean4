import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularFiniteFittedReduction
import Hilbert16.CleanRoom.Calculus.AngularFiniteMarkedRecuts
import Hilbert16.CleanRoom.Calculus.AngularMarkedCarriage
import Hilbert16.CleanRoom.Calculus.AngularMarkedScheduleData
import Hilbert16.CleanRoom.Calculus.AngularNativeMarkedData
import Hilbert16.CleanRoom.Calculus.AngularNativeScheduleData
import Hilbert16.CleanRoom.Calculus.AngularNegativeLabelThroughMarks
import Hilbert16.CleanRoom.Calculus.AngularPreparedRetainedSeam
import Hilbert16.CleanRoom.Calculus.AngularScheduledLabelValues
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveCoreMark
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.PreparedNegativePrefixValues
import Hilbert16.CleanRoom.Calculus.RetainedDerivativeChain
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.RetainedWordFrame
import Hilbert16.CleanRoom.Calculus.SelectedSharedPreparedList
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowWorkingLabelValue
import Hilbert16.CleanRoom.Calculus.ZeroLeafLabelRoomChoice
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.PacketCalculus.RawPrefixFibers
/-! # Finite scheduled estimates on a marked response

The word packets are evaluated at the same complex inputs using the
same marks. Each finite negative label takes its own fitted room.
Source: 03-separation.tex:1053–1115,1211–1255;
04-calculus.tex:42–77,407–432,494–537.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.InversePackets.DatumEstimates
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.ReserveDraft Hilbert16.CleanRoom.Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {V : ServedChart K} {D : PacketData C}
  {S : RoomComplexPathSupply C D}

private abbrev Word (d N : ℕ) := {w : List (ComplexDerivativeSlot d) // w.length ≤ N}

/-- The finite per-label estimates assemble at their common marked
response. Ordinary admission is tested in the room of each estimate. -/
theorem finiteAdmittedLabelReads_of_markedLabelValues (hm : 0 < m)
    (side : PreparedMarkedSeedPower V D S)
    (labels : ∀ (positive : C.tree.array.IsPositive) (N : ℕ),
      let Dc := retainedChain hm C D positive
      ∀ (w : Word (n + k) N) (label : ReadNegativeChild Dc N w.val),
        ∃ (U : Set (ComplexSpace n)) (jets : ℕ) (sideFloor : ℝ) (ceil : Fin m → ℝ)
          (lead angle weight decay : ℝ),
          IsOpen U ∧ Blueprint.complexify b ∈ U ∧ (∀ j, 0 < ceil j) ∧ 0 ≤ lead ∧ 0 < angle ∧ 0 < decay ∧
          WindowNegativeLabelValuesFromWhere V.mark U jets sideFloor ceil lead angle weight (min V.power 4) decay
            label.sign label.band label.coefficients (C := Dc.packet w.val)
              (NegativeLabelMarkedAdmission (C := Dc.packet w.val) V.power)) :
    PreparedFiniteAdmittedLabelReads V hm D S := by
  intro positive N
  let Dc := retainedChain hm C D positive
  refine ⟨Set.univ, min V.power 4, fun w {_ _} A lift =>
    NegativeLabelMarkedAdmission (C := Dc.packet w.val) V.power A lift, isOpen_univ, Set.mem_univ _,
    min_le_right _ _, ?_, labels positive N⟩
  intro room words configuration _ marked bounded losses
  have powers := side configuration marked bounded losses
  refine ⟨fun w => ?_, fun i => le_min (powers i) (configuration.A.test i).geometry.sidePower_upper⟩
  let cut := retainedWordRestriction hm C D w.val
  let seed (i : configuration.ι) := PacketFlagEvaluation.onSameDetermination cut.background.symm
    cut.logarithm.symm (configuration.seed i)
  exact ⟨powers, seed, fun _ => rfl⟩

#print axioms finiteAdmittedLabelReads_of_markedLabelValues

set_option maxHeartbeats 6500000 in
/-- The native scheduled reads on the selected occurrence give the
negative-prefix rate at the marks of its actual response. -/
theorem negativeRateBelowLastAfter_of_markedLabelSchedules (hm : 0 < m)
    (M : SelectedPreparedMember V C) (inside : C.realDomain ⊆ K.realDomain)
    (side : PreparedMarkedSeedPower V D S) (scheduled : SelectedMarkedLabelSchedules M inside hm D) :
    NegativeRateBelowLastAfterWithSourceLosses D S V.mark := by
  apply negativeRateBelowLastAfter_of_admitted_label_reads hm
  refine finiteAdmittedLabelReads_of_markedLabelValues hm side ?_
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

#print axioms negativeRateBelowLastAfter_of_markedLabelSchedules

/-- The native calculations and the side-power bound give the exact
cutoff-floor estimate for a marked member. -/
theorem negativeRateBelowLastAfter_of_markedNativeSchedules (hm : 0 < m)
    (native : PreparedMarkedNativeSchedules V D hm) :
    NegativeRateBelowLastAfterWithSourceLosses D S V.mark := by
  obtain ⟨power, M, inside, scheduled⟩ := native
  exact negativeRateBelowLastAfter_of_markedLabelSchedules hm M inside
    (PreparedMarkedSeedPower.of_carrier power) scheduled

#print axioms negativeRateBelowLastAfter_of_markedNativeSchedules

set_option maxHeartbeats 6500000 in
/-- Order-indexed native windows on the selected retained packets
give the negative-prefix estimate of their original marked response. -/
theorem negativeRateBelowLastAfter_of_scheduledHistories (hm : 0 < m)
    (M : SelectedPreparedMember V C) (inside : C.realDomain ⊆ K.realDomain)
    (side : PreparedMarkedSeedPower V D S) {depth : RayDepth V.chart}
    (backgrounds : ∃ U : Set (ComplexSpace n), RealNeighbourhood V.chart U ∧ WindowBackgroundsIn V.chart U V.order)
    (windows : ∀ bound : ℕ, ∃ (U : Set (ComplexSpace n)) (ceiling : Fin m → ℝ) (jets : ℕ),
      RealNeighbourhood V.chart U ∧ (∀ j, 0 < ceiling j) ∧
      ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ bound → Q.taylorOrder ≤ bound →
        (∀ j, Q.maximumJoinEpsilon j ≤ ceiling j) →
        WindowServesRoomsWith V.chart V.mark V.order V.power U depth jets Q)
    (native : SelectedScheduleHistories M inside hm D depth) :
    NegativeRateBelowLastAfterWithSourceLosses D S V.mark := by
  apply negativeRateBelowLastAfter_of_admitted_label_reads hm
  refine finiteAdmittedLabelReads_of_markedLabelValues hm side ?_
  intro positive N Dc w label
  let word := retainedPreparedMember hm D M w.val
  let chart := retainedMarkedScheduleChart M inside hm D w.val
  have core : (word.atoms word.selected).core = Dc.packet w.val := word.core
  have regime : PacketRegimeWitness (word.atoms word.selected).core :=
    core.symm ▸ (retainedWordPacket hm C D w.val).2.regime
  have positiveWord : (word.atoms word.selected).core.tree.array.IsPositive := core.symm ▸ Dc.positive w.val
  have reachable : reachableRawPrefix (word.atoms word.selected).core.tree label.sign
      (Nat.succ_le_of_lt label.band.isLt) label.coefficients := core.symm ▸ label.reachable
  obtain ⟨U, jets, sideFloor, cap, lead, angle, weight, decay, openU, memU, cap0, lead0, angle0, decay0, values⟩ :=
    word.answers.exists_negativeLabelValues_of_fittedNativeHistories word.shapes word.selected chart rfl rfl rfl regime
      positiveWord label.sign label.band label.nonterminal label.coefficients reachable label.negative backgrounds windows
      (native w.val) (min V.power 4) (lt_min V.room (by norm_num)) (min_le_left _ _)
  change WindowNegativeLabelValuesFromWhere V.mark U jets sideFloor cap lead angle weight (min V.power 4) decay
    label.sign label.band label.coefficients (C := (word.atoms word.selected).core)
    (NegativeLabelMarkedAdmission (C := (word.atoms word.selected).core) V.power) at values
  rw [core] at values
  exact ⟨U, jets, sideFloor, cap, lead, angle, weight, decay, openU, memU, cap0, lead0, angle0, decay0, values⟩

#print axioms negativeRateBelowLastAfter_of_scheduledHistories

/-- The fitted bounded windows and exact native reads of a marked
member's actual retained list. -/
def PreparedMarkedScheduleInputs (V : ServedChart K) (D : PacketData C)
    (S : RoomComplexPathSupply C D) (hm : 0 < m) : Prop :=
  ∃ (M : SelectedPreparedMember V C) (inside : C.realDomain ⊆ K.realDomain) (depth : RayDepth V.chart),
    PreparedMarkedSeedPower V D S ∧ SelectedScheduleHistories M inside hm D depth ∧
    (∃ U : Set (ComplexSpace n), RealNeighbourhood V.chart U ∧ WindowBackgroundsIn V.chart U V.order) ∧
    ∀ B : ℕ, ∃ (U : Set (ComplexSpace n)) (ceiling : Fin m → ℝ) (jets : ℕ),
      RealNeighbourhood V.chart U ∧ (∀ j, 0 < ceiling j) ∧
      ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ B → Q.taylorOrder ≤ B →
        (∀ j, Q.maximumJoinEpsilon j ≤ ceiling j) →
        WindowServesRoomsWith V.chart V.mark V.order V.power U depth jets Q

/-- The exact marked-member estimate follows from its finite native
window calculations, including the side power of the admitted seed. -/
theorem preparedNegativePrefixValues_of_markedScheduleInputs
    (prepare : ∀ {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
      {C K : PacketCore Tag F n b} (V : ServedChart K)
      (D : PacketData C) (S : RoomComplexPathSupply C D) (hm : 0 < m),
      PreparedMarkedRead V D S → PreparedMarkedScheduleInputs V D S hm) :
    PreparedNegativePrefixValues := by
  intro Tag m n k F b C K V D S hm marked
  obtain ⟨M, inside, _, side, native, backgrounds, windows⟩ := prepare V D S hm marked
  exact negativeRateBelowLastAfter_of_scheduledHistories hm M inside side backgrounds windows native

#print axioms preparedNegativePrefixValues_of_markedScheduleInputs

end Hilbert16.CleanRoom.Route
