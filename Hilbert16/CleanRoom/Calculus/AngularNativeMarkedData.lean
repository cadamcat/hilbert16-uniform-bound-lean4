import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularNativeScheduleData
import Hilbert16.CleanRoom.Calculus.AngularPreparedRetainedSeam
import Hilbert16.CleanRoom.Calculus.PositiveDerivExpand
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.RetainedWordFrame
import Hilbert16.CleanRoom.Calculus.SelectedSharedPreparedList
import Hilbert16.CleanRoom.Calculus.SolvedSlotCharts
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.PacketCalculus.RawPrefixFibers
/-! # The histories of marked negative-label calculations -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.InversePackets.DatumEstimates
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.ReserveDraft Hilbert16.CleanRoom.Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {V : ServedChart K} {D : PacketData C}
  {S : RoomComplexPathSupply C D}

/-- The selected word is read on the chart of the original occurrence. -/
def retainedMarkedScheduleChart (M : SelectedPreparedMember V C)
    (inside : C.realDomain ⊆ K.realDomain) (hm : 0 < m) (D : PacketData C)
    (w : List (ComplexDerivativeSlot (n + k))) :
    let word := retainedPreparedMember hm D M w
    ServedChart (word.atoms word.selected).core :=
  let word := retainedPreparedMember hm D M w
  let atom := word.atoms word.selected
  let wordInside : (retainedWordPacket hm C D w).1.realDomain ⊆ K.realDomain :=
    (retainedWordRestriction hm C D w).real_subset.trans inside
  Series.ServedChart.ofFrame V atom.background_frame atom.logarithm_frame (word.core.symm ▸ wordInside)
    (fun x _ => congrFun atom.realLift_frame x)

/-- The native history receipt for the scheduled retained members of
the selected list occurrence. -/
def SelectedScheduleHistories (M : SelectedPreparedMember V C) (inside : C.realDomain ⊆ K.realDomain)
    (hm : 0 < m) (D : PacketData C) (depth : RayDepth V.chart) : Prop :=
  ∀ w : List (ComplexDerivativeSlot (n + k)),
    let word := retainedPreparedMember hm D M w
    let chart := retainedMarkedScheduleChart M inside hm D w
    word.answers.FittedNativeHistoryStores word.shapes word.selected chart rfl rfl rfl depth

/-- For each negative label of a retained packet, the marked
occurrence supplies one scheduled calculation and its native histories.
Source: 03-separation.tex:1053–1115,1211–1255,1335–1354;
04-calculus.tex:42–77,407–432,494–537,795–817. -/
def SelectedMarkedLabelSchedules (M : SelectedPreparedMember V C) (inside : C.realDomain ⊆ K.realDomain)
    (hm : 0 < m) (D : PacketData C) : Prop :=
  ∀ (w : List (ComplexDerivativeSlot (n + k))) (sign : Bool) (p : Fin m), p.val + 1 < m →
    ∀ α : Space (p.val + 1),
      let word := retainedPreparedMember hm D M w
      let chart := retainedMarkedScheduleChart M inside hm D w
      reachableRawPrefix (word.atoms word.selected).core.tree sign (Nat.succ_le_of_lt p.isLt) α →
      FirstNegative α →
      word.answers.CertifiedNegativeLabelSchedule word.shapes word.selected chart rfl rfl rfl p α

/-- The actual selected list supplies its native calculations on the
marked chart. Its carrier bounds the side power of the admitted seed.
Source: 03-separation.tex:91–112,142–147,1335–1354;
04-calculus.tex:42–77,223–241,494–537,795–817. -/
def PreparedMarkedNativeSchedules (V : ServedChart K) (D : PacketData C) (hm : 0 < m) : Prop :=
  D.carrier.sidePower ≤ V.power ∧
    ∃ (M : SelectedPreparedMember V C) (inside : C.realDomain ⊆ K.realDomain),
      SelectedMarkedLabelSchedules M inside hm D

end Hilbert16.CleanRoom.Route
