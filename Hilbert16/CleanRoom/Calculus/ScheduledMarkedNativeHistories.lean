import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularFiniteFittedReduction
import Hilbert16.CleanRoom.Calculus.AngularFiniteMarkedRecuts
import Hilbert16.CleanRoom.Calculus.AngularFramedNestedChild
import Hilbert16.CleanRoom.Calculus.AngularNegativeLabelThroughMarks
import Hilbert16.CleanRoom.Calculus.AngularScheduledMarkedAssembly
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveDerivExpand
import Hilbert16.CleanRoom.Calculus.PreparedNegativePrefixValues
import Hilbert16.CleanRoom.Calculus.ReservedWindowPreparedRootRead
import Hilbert16.CleanRoom.Calculus.RetainedDerivativeChain
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.RetainedWordFrame
import Hilbert16.CleanRoom.Calculus.ScheduledCutoffSuccessors
import Hilbert16.CleanRoom.Calculus.ScheduledNegativeLabelValues
import Hilbert16.CleanRoom.Calculus.ScheduledPhaseChoices
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledWordData
import Hilbert16.CleanRoom.Calculus.SolvedSlotCharts
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowWorkingLabelValue
import Hilbert16.CleanRoom.Calculus.ZeroLeafLabelRoomChoice
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawWindowLiftReference
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.PrefixSupport
/-! # The finite negative-label calculation at a scheduled list occurrence

The scalar reads the actual cuts of the selected word on its chart.
The history store uses that scalar with one common angular cap.
Source: `03-separation.tex:1053–1115,1211–1255,1335–1354`;
`04-calculus.tex:42–77,407–432,494–537,795–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus Cleanup

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {K : PacketCore Tag F n b} {V : ServedChart K} {L : Fin v → FrameAtom K}
  {G : Fin v → PacketRequest m n k b → ℝ}
  {C : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ}

/-- One finite negative-label calculation on the selected occurrence.
Its numerical work uses the charts of the literal prepared answers,
and its histories already belong to a common datum. -/
def PreparedListAnswerData.ScheduledLabelHistory (S : PreparedListAnswerData V L G)
    (shape : ∀ e R Q, R.SameGrowthShape Q → G e R = G e Q) (e : Fin v)
    (chart : ServedChart (L e).core) (room : chart.carrier.room = V.carrier.room)
    (background : chart.carrier.background = V.carrier.background)
    (power : chart.carrier.sidePower = V.carrier.sidePower) (p : Fin m) (α : Space (p.val + 1)) : Prop :=
  ∃ ν : Retest.FlagExponent m,
    let ell := exponentCoordinates m ν
    (∃ j : Fin m, (∀ i < j, ell i = 0) ∧ ell j < 0) ∧
      prefixCoefficients ell p = Fin.init α ∧
      α (Fin.last p.val) ∈ earlierChildSet (L e).core p ell (ell p) ∧
      ∃ (near : Set (ComplexSpace n)) (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j),
        let original := S.scheduledScalar shape e
        let scalar := original.withCarrier chart.carrier room background power
        let P := scalar.withAngularCap (shape e) cap positive
        ∃ (seed : P.Answer) (schedule : ScheduledNegativeLabel P seed ell p (α (Fin.last p.val)))
          (depth : RayDepth chart.chart) (jets : ℕ),
          RealNeighbourhood chart.chart near ∧ (P.admission seed).ordinary.larger ⊆ near ∧
          WindowBackgroundsIn chart.chart near chart.order ∧ (P.working seed).retainedJoins = ∅ ∧
          ScheduledHistoryStore chart near P seed schedule depth jets

/-- The native store is needed only on one selected calculation for
this label. Its cofinal seed and its measured continuations are read at
the recorded contours. -/
theorem PreparedListAnswerData.exists_negativeLabelValues_of_scheduledHistory
    (S : PreparedListAnswerData V L G)
    (shape : ∀ e R Q, R.SameGrowthShape Q → G e R = G e Q) (e : Fin v)
    (chart : ServedChart (L e).core) (room : chart.carrier.room = V.carrier.room)
    (background : chart.carrier.background = V.carrier.background)
    (samePower : chart.carrier.sidePower = V.carrier.sidePower)
    (regime : PacketRegimeWitness (L e).core) (positive : (L e).core.tree.array.IsPositive)
    (sign : Bool) (p : Fin m) (hp : p.val + 1 < m) (α : Space (p.val + 1))
    (scheduled : S.ScheduledLabelHistory shape e chart room background samePower p α)
    (power : ℝ) (low : 2 < power) (high : power ≤ chart.power) :
    ∃ (U : Set (ComplexSpace n)) (jets : ℕ) (sideFloor : ℝ) (ceil : Fin m → ℝ)
      (lead angle weight decay : ℝ), IsOpen U ∧ Blueprint.complexify b ∈ U ∧ (∀ j, 0 < ceil j) ∧
      0 ≤ lead ∧ 0 < angle ∧ 0 < decay ∧ WindowNegativeLabelValuesFromWhere chart.mark U jets sideFloor ceil
        lead angle weight power decay sign p α (C := (L e).core) (NegativeLabelMarkedAdmission (C := (L e).core) chart.power) := by
  obtain ⟨ν, neg, prefixEq, earlier, near, cap, cap0, seed, schedule, depth, jets, neighbourhood, roomWithin,
    bounds, joins, D, tails, recorded, side, lead, need, lag, lead0, servedSeed, points⟩ := scheduled
  let original := S.scheduledScalar shape e
  let scalar := original.withCarrier chart.carrier room background samePower
  let P := scalar.withAngularCap (shape e) cap cap0
  exact exists_negativeLabelValues_of_scheduledData chart near D P tails regime
    P.cutoffs seed ν positive neg joins sign p hp α prefixEq earlier schedule
    recorded neighbourhood roomWithin (pointOrder := need) (Dfix := lag) lead0 servedSeed bounds (@points) power low high

#print axioms PreparedListAnswerData.exists_negativeLabelValues_of_scheduledHistory

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.InversePackets.DatumEstimates
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.ReserveDraft Hilbert16.CleanRoom.Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {V : ServedChart K} {D : PacketData C}
  {S : RoomComplexPathSupply C D}

/-- The selected word is read on the chart of the original occurrence. -/
def scheduledWordChart (M : ScheduledWordData V C)
    (inside : C.realDomain ⊆ K.realDomain) (hm : 0 < m) (D : PacketData C)
    (w : List (ComplexDerivativeSlot (n + k))) :
    let word := scheduledWordData hm D M w
    ServedChart (word.atoms word.selected).core :=
  let word := scheduledWordData hm D M w
  let atom := word.atoms word.selected
  let wordInside : (retainedWordPacket hm C D w).1.realDomain ⊆ K.realDomain :=
    (retainedWordRestriction hm C D w).real_subset.trans inside
  Series.ServedChart.ofFrame V atom.background_frame atom.logarithm_frame (word.core.symm ▸ wordInside)
    (fun x _ => congrFun atom.realLift_frame x)

/-- For each negative label of a retained packet, the marked
occurrence supplies one scheduled calculation and its native histories.
Source: 03-separation.tex:1053–1115,1211–1255,1335–1354;
04-calculus.tex:42–77,407–432,494–537,795–817. -/
def ScheduledWordHistories (M : ScheduledWordData V C) (inside : C.realDomain ⊆ K.realDomain)
    (hm : 0 < m) (D : PacketData C) : Prop :=
  ∀ (w : List (ComplexDerivativeSlot (n + k))) (sign : Bool) (p : Fin m), p.val + 1 < m →
    ∀ α : Space (p.val + 1),
      let word := scheduledWordData hm D M w
      let chart := scheduledWordChart M inside hm D w
      reachableRawPrefix (word.atoms word.selected).core.tree sign (Nat.succ_le_of_lt p.isLt) α →
      FirstNegative α →
      word.answers.ScheduledLabelHistory word.shapes word.selected chart rfl rfl rfl p α

/-- The actual selected list supplies its native calculations on the
marked chart. Its carrier bounds the side power of the admitted seed.
Source: 03-separation.tex:91–112,142–147,1335–1354;
04-calculus.tex:42–77,223–241,494–537,795–817. -/
def ScheduledMarkedNativeHistories (V : ServedChart K) (D : PacketData C) (hm : 0 < m) : Prop :=
  D.carrier.sidePower ≤ V.power ∧
    ∃ (M : ScheduledWordData V C) (inside : C.realDomain ⊆ K.realDomain),
      M.Selected ∧ ScheduledWordHistories M inside hm D

set_option maxHeartbeats 6500000 in
/-- The native scheduled reads on the selected occurrence give the
negative-prefix rate at the marks of its actual response. -/
theorem negativeRateBelowLastAfter_of_scheduledWords (hm : 0 < m)
    (M : ScheduledWordData V C) (inside : C.realDomain ⊆ K.realDomain)
    (side : PreparedMarkedSeedPower V D S) (scheduled : ScheduledWordHistories M inside hm D) :
    NegativeRateBelowLastAfterWithSourceLosses D S V.mark := by
  apply negativeRateBelowLastAfter_of_admitted_label_reads hm
  refine finiteAdmittedLabelReads_of_markedLabelValues hm side ?_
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

#print axioms negativeRateBelowLastAfter_of_scheduledWords

/-- The native calculations and the side-power bound give the exact
cutoff-floor estimate for a marked member. -/
theorem negativeRateBelowLastAfter_of_scheduledNativeHistories (hm : 0 < m)
    (native : ScheduledMarkedNativeHistories V D hm) :
    NegativeRateBelowLastAfterWithSourceLosses D S V.mark := by
  obtain ⟨power, M, inside, _, scheduled⟩ := native
  exact negativeRateBelowLastAfter_of_scheduledWords hm M inside
    (PreparedMarkedSeedPower.of_carrier power) scheduled

#print axioms negativeRateBelowLastAfter_of_scheduledNativeHistories

end Hilbert16.CleanRoom.Route
