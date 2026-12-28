import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.ExplicitFreePath
import Hilbert16.CleanRoom.Calculus.FiniteCalculation
import Hilbert16.CleanRoom.Calculus.ReservedWindowEarlierSiblings
import Hilbert16.CleanRoom.Calculus.ReservedWindowMeasuredLabel
import Hilbert16.CleanRoom.Calculus.ReservedWindowRootFits
import Hilbert16.CleanRoom.Calculus.ReservedWindowSelectedChild
import Hilbert16.CleanRoom.Calculus.ReservedWindowSelectedPrefix
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.TerminalWorkingTail
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.ZeroLeafCofinalReach
import Hilbert16.CleanRoom.Calculus.ZeroLeafEarlierNumbers
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingLabelData
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawChartPaths
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.CleanRoom.Tools.JointLawWindowCertifiedHistories
import Hilbert16.CleanRoom.Tools.JointLawWindowTrackedRestriction
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.FirstLeafRootRequest
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The value of a selected earlier child -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.OwnAnswers

open Set Filter Hilbert16.Blueprint Hilbert16.Separation Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {P : OwnAnswers V growth}
  {service : RoomService V near} {regime : PacketRegimeWitness C} {within : P.FirstRoomsIn service}

local notation "H" => (P.windowTrackedHistories service regime within)

set_option maxHeartbeats 4500000 in
/-- Read the earlier raw child on the original seed after selecting the
leading prefix and measuring its actual earlier donors. The angle,
side and decay come from this one bounded family.
Source: `03-separation.tex:91–112,1236–1287,1335–1427`; `04-calculus.tex:40–77,504–532`. -/
theorem exists_selectedWindowNegativeChild
    (laterFamilies : (H).LaterFamilies) (targets : (H).TargetFamilies) (probes : (H).ProbesAndAims)
    (order : ℕ) (coherence : PacketCoherence C order P.plan)
    (ν : Retest.FlagExponent m) {R₀ : PacketRequest m n k b} (fits : ChainRootFitsAt C R₀ ν)
    (zero : ∀ (j : Fin m) (t : ℝ), t < exponentCoordinates m ν j →
      ZeroSubtree C.tree (PacketLabel.child j (prefixCoefficients (exponentCoordinates m ν) j) t))
    {p : Fin m} (hp : p.val + 1 < m) (c : ℝ)
    (hc : c ∈ earlierChildSet C p (exponentCoordinates m ν) (exponentCoordinates m ν p))
    (window : ∀ bound : ℕ,
      ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ bound → Q.taylorOrder ≤ bound →
        (∀ j, Q.maximumJoinEpsilon j ≤ service.ceiling bound j) →
        ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets Q)
    (backgrounds : WindowBackgroundsIn V.chart near V.order)
    {start : Fin m} (before : start ≤ p)
    (root : TerminalWorkingPrefix ((H).datum regime laterFamilies targets probes order coherence) start (exponentCoordinates m ν))
    (inside : root.request.ordinary.larger ⊆ R₀.ordinary.larger)
    (held : WindowTrackedFamily V near growth root.source.family root.source.evaluation)
    (exactRoot : root.source.Exact) (clockRoot : ClockValuesAtMost root.source.family.threshold 0)
    {R : PacketRequest m n k b}
    {S : ControlledHistoryFamily ((H).datum regime laterFamilies targets probes order coherence) R}
    {N : ℕ} {advance : ℝ} (started : CofinalRoomAdvance S root.source N advance) :
    ∃ lead angle weight decay : ℝ, 0 < angle ∧ 0 < decay ∧
      Nonempty (WorkingLabelRead S p (exponentCoordinates m ν) c hp lead angle weight 2 decay) := by
  let D := (H).datum regime laterFamilies targets probes order coherence
  let ell := exponentCoordinates m ν
  obtain ⟨_, _, focus, reached, room, tracked, exactFocus, clock⟩ :=
    exists_selectedWindowPrefix_atBand laterFamilies targets probes order coherence ν fits zero window backgrounds
      before root inside held exactRoot clockRoot
  have earlier (t : ℝ) (ht : t ∈ earlierChildSet C p ell c) : t ∈ earlierChildSet C p ell (ell p) :=
    ⟨ht.1, Set.mem_Iio.mpr ((Set.mem_Iio.mp ht.2).trans (Set.mem_Iio.mp hc.2))⟩
  obtain ⟨_, parent, upgrades, tail, exactParent, trackedParent, clockParent⟩ :=
    exists_selectedWindowEarlierUpgrades laterFamilies targets probes order coherence focus c hp window backgrounds
      tracked exactFocus clock (fun t ht ε hε => (fits.2 p hp focus.request room t (Or.inr (earlier t ht)) ε hε).1)
      (fun t ht => zero p t (Set.mem_Iio.mp (earlier t ht).2))
  have roomParent : parent.request.ordinary.larger ⊆ R₀.ordinary.larger := by
    rw [tail.request]
    exact room
  let old := max (clockValue parent.coupling.control.far.threshold) (clockValue parent.coupling.coupled.bounds.threshold)
  have control : ClockValuesAtMost parent.coupling.control.far.threshold old :=
    fun e he hc => (le_clockValue he hc).trans (le_max_left _ _)
  have packet : ClockValuesAtMost parent.coupling.coupled.bounds.threshold old :=
    fun e he hc => (le_clockValue he hc).trans (le_max_right _ _)
  obtain ⟨_, donor, _, step, domains, donorHeld, _, _, controlDonor, boundsDonor, inner⟩ :=
    exists_selectedCoupledChild laterFamilies targets probes order coherence parent c hp upgrades window backgrounds
      trackedParent (fun ε hε => (fits.2 p hp parent.request roomParent c (Or.inr hc) ε hε).1) control packet clockParent
  have cert {j : Fin m} {coordinates : Space m} (Q : TerminalWorkingPrefix D j coordinates)
      (hQ : WindowTrackedFamily V near growth Q.source.family Q.source.evaluation) (n : ℕ) :
      D.uniform_forward_anchors.certified Q.request
        (Q.source.reindexCofinal (fun i => i + n) (tendsto_add_atTop_nat n)) := by
    obtain ⟨answer, request, _⟩ := Q.certified
    exact ⟨answer, request, hQ.reindex (fun i => i + n)⟩
  obtain ⟨angles, _, sides⟩ := donorHeld.angular
  have side (q : ℕ) : (donor.source.family.test q).geometry.sideWeight + 3 ≤ angles.side + 3 := by
    rw [(sides q).2.1]
  obtain ⟨nums, read⟩ := WorkingLabelRead.of_answeredZeroChild_on_rates parent donor
    ((started.trans reached).on_working_prefix_tail tail) step domains exactParent (cert parent trackedParent)
    (cert donor donorHeld) regime (fun q => (donorHeld.explicit q).tuned.follows) (zero p c (Set.mem_Iio.mp hc.2))
    control controlDonor boundsDonor (fun h => (inner h).1) (fun h => (inner h).2) side
    (fun q => (donor.source.family.test q).geometry.sidePower_lower)
  exact ⟨_, _, _, _, half_pos nums.positive_angle, nums.positive_precision, read⟩

#print axioms exists_selectedWindowNegativeChild

end Hilbert16.CleanRoom.JointGrowth.OwnAnswers
