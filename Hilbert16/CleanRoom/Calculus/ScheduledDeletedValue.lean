import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularMarkedScheduleData
import Hilbert16.CleanRoom.Calculus.AngularNativeMarkedData
import Hilbert16.CleanRoom.Calculus.AngularNativeScheduleData
import Hilbert16.CleanRoom.Calculus.AngularNegativeLabelThroughMarks
import Hilbert16.CleanRoom.Calculus.AngularPreparedRetainedSeam
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.ChartCarriedPlans
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PositiveDerivExpand
import Hilbert16.CleanRoom.Calculus.PositiveNegativeJets
import Hilbert16.CleanRoom.Calculus.PreparedNegativePrefixValues
import Hilbert16.CleanRoom.Calculus.PreparedRetainedReplyInputs
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.ScheduledChartInduction
import Hilbert16.CleanRoom.Calculus.ScheduledFullMarkedRate
import Hilbert16.CleanRoom.Calculus.ScheduledMarkedNativeHistories
import Hilbert16.CleanRoom.Calculus.ScheduledMarkedRead
import Hilbert16.CleanRoom.Calculus.ScheduledWordData
import Hilbert16.CleanRoom.Calculus.SelectedSharedPreparedList
import Hilbert16.CleanRoom.Calculus.WindowWorkingLabelValue
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPositiveAngularReplies
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.RawPrefixFibers
/-! # The finite negative children and their marked value readings

The indices are those of the original scalar, including children
with zero terminal data. At order zero the retained packet is the
original one. Each nonterminal deleted child therefore has a value
estimate from the marked history of the empty derivative word.
Source: `03-separation.tex:1053–1115,1211–1255,1335–1354`,
`04-calculus.tex:34–77,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus Hilbert16.InversePackets.DatumEstimates
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.ReserveDraft Hilbert16.CleanRoom.Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {V : ServedChart K} {D : PacketData C}
  {S : RoomComplexPathSupply C D}

structure DeletedChild (C : PacketCore Tag F n b) where
  sign : Bool
  band : Fin m
  next : band.val + 1 < m
  exponent : ℝ
  member : exponent ∈ C.tree.children sign band 0
  negative : exponent < 0

instance (C : PacketCore Tag F n b) : Finite (DeletedChild C) := by
  let I := Σ s : Bool, Σ j : Fin m, ↥(C.tree.children s j 0 ∩ Iic 0)
  letI (s : Bool) (j : Fin m) : Finite ↥(C.tree.children s j 0 ∩ Iic 0) :=
    (C.tree.children_left_finite s j 0 0).to_subtype
  let f (a : DeletedChild C) : I := ⟨a.sign, a.band, a.exponent, a.member, a.negative.le⟩
  apply Finite.of_injective f
  rintro ⟨s, j, _, x, _, _⟩ ⟨t, l, _, y, _, _⟩ h
  have hs : s = t := congrArg (fun z : I => z.1) h
  have hj : j = l := congrArg (fun z : I => z.2.1) h
  have hx : x = y := congrArg (fun z : I => z.2.2.val) h
  subst t l y
  rfl

def DeletedChild.coefficients (d : DeletedChild C) : Space (d.band.val + 1) :=
  Fin.snoc 0 d.exponent

theorem DeletedChild.reachable (d : DeletedChild C) (pruned : ZeroPrefixPruned C) :
    reachableRawPrefix C.tree d.sign (Nat.succ_le_of_lt d.band.isLt) d.coefficients :=
  (reachableRawPrefix_snoc_iff C.tree d.sign d.band 0 d.exponent _).mpr
    ⟨pruned _ _ _ d.member, d.member⟩

def DeletedChild.MarkedValue (d : DeletedChild C) (V : ServedChart K) : Prop :=
  ∃ (U : Set (ComplexSpace n)) (jets : ℕ) (sideFloor : ℝ) (cap : Fin m → ℝ)
    (lead angle weight decay : ℝ), IsOpen U ∧ Blueprint.complexify b ∈ U ∧ (∀ j, 0 < cap j) ∧
    0 ≤ lead ∧ 0 < angle ∧ 0 < decay ∧ WindowNegativeLabelValuesFromWhere V.mark U jets sideFloor cap
      lead angle weight (min V.power 4) decay d.sign d.band d.coefficients
      (C := C) (NegativeLabelMarkedAdmission (C := C) V.power)

set_option maxHeartbeats 3200000 in
theorem PreparedCleanupAt.deletedValue (paid : PreparedCleanupAt V D S)
    (positive : C.tree.array.IsPositive) (pruned : ZeroPrefixPruned C) (d : DeletedChild C) :
    d.MarkedValue V := by
  have hm := (Nat.zero_le _).trans_lt C.firstBand.isLt
  have neg : FirstNegative d.coefficients := firstNegative_snoc_zero d.negative
  rcases paid with clean|marked|scheduled
  · exact (d.negative.not_ge (clean d.sign d.band d.next d.exponent d.member)).elim
  · obtain ⟨_, M, inside, history⟩ := marked.2.2.2.2.2.2.2 hm
    let word := retainedPreparedMember hm D M []
    let chart := retainedMarkedScheduleChart M inside hm D []
    have core : (word.atoms word.selected).core = C := word.core
    have regime : PacketRegimeWitness (word.atoms word.selected).core := core.symm ▸ D.regime
    have pos : (word.atoms word.selected).core.tree.array.IsPositive := core.symm ▸ positive
    have reach : reachableRawPrefix (word.atoms word.selected).core.tree d.sign
        (Nat.succ_le_of_lt d.band.isLt) d.coefficients := core.symm ▸ d.reachable pruned
    have store := history [] d.sign d.band d.next d.coefficients reach neg
    obtain ⟨U, J, side, cap, lead, angle, weight, decay, op, mem, cap0, lead0, angle0, decay0, values⟩ :=
      word.answers.exists_negativeLabelValues_of_certifiedSchedule word.shapes word.selected chart rfl rfl rfl regime
        pos d.sign d.band d.next d.coefficients store (min V.power 4) (lt_min V.room (by norm_num)) (min_le_left _ _)
    change WindowNegativeLabelValuesFromWhere V.mark U J side cap lead angle weight (min V.power 4) decay
      d.sign d.band d.coefficients (C := (word.atoms word.selected).core)
      (NegativeLabelMarkedAdmission (C := (word.atoms word.selected).core) V.power) at values
    rw [core] at values
    exact ⟨U, J, side, cap, lead, angle, weight, decay, op, mem, cap0, lead0, angle0, decay0, values⟩
  · obtain ⟨_, M, inside, _, history⟩ := scheduled.2.2.2.2.2.2.2 hm
    let word := scheduledWordData hm D M []
    let chart := scheduledWordChart M inside hm D []
    have core : (word.atoms word.selected).core = C := word.core
    have regime : PacketRegimeWitness (word.atoms word.selected).core := core.symm ▸ D.regime
    have pos : (word.atoms word.selected).core.tree.array.IsPositive := core.symm ▸ positive
    have reach : reachableRawPrefix (word.atoms word.selected).core.tree d.sign
        (Nat.succ_le_of_lt d.band.isLt) d.coefficients := core.symm ▸ d.reachable pruned
    have store := history [] d.sign d.band d.next d.coefficients reach neg
    obtain ⟨U, J, side, cap, lead, angle, weight, decay, op, mem, cap0, lead0, angle0, decay0, values⟩ :=
      word.answers.exists_negativeLabelValues_of_scheduledHistory word.shapes word.selected chart rfl rfl rfl regime
        pos d.sign d.band d.next d.coefficients store (min V.power 4) (lt_min V.room (by norm_num)) (min_le_left _ _)
    change WindowNegativeLabelValuesFromWhere V.mark U J side cap lead angle weight (min V.power 4) decay
      d.sign d.band d.coefficients (C := (word.atoms word.selected).core)
      (NegativeLabelMarkedAdmission (C := (word.atoms word.selected).core) V.power) at values
    rw [core] at values
    exact ⟨U, J, side, cap, lead, angle, weight, decay, op, mem, cap0, lead0, angle0, decay0, values⟩

#print axioms DeletedChild.reachable
#print axioms PreparedCleanupAt.deletedValue

end Hilbert16.CleanRoom.Route
