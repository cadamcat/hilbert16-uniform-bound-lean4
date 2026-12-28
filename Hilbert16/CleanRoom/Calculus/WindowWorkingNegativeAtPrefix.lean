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
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SelectedScalarLaterPrecision
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TerminalTrackedAdvance
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.TerminalWorkingTail
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.Calculus.WindowWorkingDonorNumbers
import Hilbert16.CleanRoom.Calculus.WindowWorkingEarlierNumbers
import Hilbert16.CleanRoom.Calculus.WindowWorkingPrefixNumbers
import Hilbert16.CleanRoom.Calculus.ZeroLeafCofinalReach
import Hilbert16.CleanRoom.Calculus.ZeroLeafEarlierNumbers
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingEarlierNumbers
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingLabel
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingLabelData
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawChartPaths
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWindowCertifiedHistories
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The selected negative child of an already reached prefix

Earlier children and the negative child use separate, ordered upgrades.
The estimate at the negative label reads the same original points along
the reached prefix and its selected donor.
Source: `03-separation.tex:91–112,1236–1264,1335–1392`;
`04-calculus.tex:504–532`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.OwnAnswers

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Cleanup
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ}
  {P : OwnAnswers V growth} {service : RoomService V near} {regime : PacketRegimeWitness C}
  {within : P.FirstRoomsIn service}

local notation "H" => (P.windowTrackedHistories service regime within)

set_option maxHeartbeats 6500000 in
/-- Select the numerical estimate at one negative child after the given prefix. -/
theorem exists_window_working_negative_at_prefix_atPower (later : (H).LaterFamilies) (targets : (H).TargetFamilies)
    (probes : (H).ProbesAndAims) (order : ℕ) (coherence : PacketCoherence C order P.plan)
    (answer : P.answers.Answer) (p : Fin m) (ν : Retest.FlagExponent m) (hp : p.val + 1 < m)
    (c : ℝ) (O : OrdinaryRoom n b) (advance clock : ℝ) (clock0 : 0 ≤ clock)
    (side power σ : ℝ) (powerLow : 2 < power) (powerHigh : power ≤ V.power) (σ0 : 0 < σ)
    (eps cap : Fin m → ℝ) (eps0 : ∀ j, 0 < eps j) (cap0 : ∀ j, 0 < cap j)
    (keptEps : ∀ j ∈ (P.answers.working answer).retainedJoins, eps j ≤ (P.answers.working answer).maximumJoinEpsilon j)
    (hc : c ∈ earlierChildSet C p (exponentCoordinates m ν) (exponentCoordinates m ν p))
    (zero : ∀ t < exponentCoordinates m ν p,
      ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients (exponentCoordinates m ν) p) t))
    (prepare : ∀ t ∈ earlierChildSet C p (exponentCoordinates m ν) (exponentCoordinates m ν p),
      ∀ ε : ℝ, 0 < ε → P.answers.PreciseLaterAt answer
        (childRequestAt C (P.answers.working answer) p (exponentCoordinates m ν) t 1 one_pos)
        eps (fun j => min (cap j) ε))
    (R₀ : PacketRequest m n k b)
    (windowService : ∀ (T : ℕ) (Q : PacketRequest m n k b), Q.jetOrder ≤ T → Q.taylorOrder ≤ T →
      (∀ j, Q.maximumJoinEpsilon j ≤ service.ceiling T j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets Q)
    (backgrounds : WindowBackgroundsIn V.chart near V.order) :
    let D := (H).datum regime later targets probes order coherence
    let R := P.answers.working answer
    ∃ L θ A c₀ : ℝ, 0 < θ ∧ 0 < c₀ ∧
      ∀ Seed : ControlledHistoryFamily D R₀ → Prop,
        (∀ S : ControlledHistoryFamily D R₀, D.uniform_forward_anchors.certified R₀ S → Seed S →
          ∃ (N : ℕ) (Q : TerminalWorkingPrefix D p (exponentCoordinates m ν)),
            WindowWorkingPrefixWithNumbers V near growth O R clock side power σ eps Q ∧
            CofinalRoomAdvance S Q.source N advance) →
        ∀ S : ControlledHistoryFamily D R₀, D.uniform_forward_anchors.certified R₀ S → Seed S →
          Nonempty (WorkingLabelRead S p (exponentCoordinates m ν) c hp L θ A power c₀) := by
  dsimp only
  let D := (H).datum regime later targets probes order coherence
  let ell := exponentCoordinates m ν
  let R := P.answers.working answer
  have earlier (t : ℝ) (ht : t ∈ earlierChildSet C p ell c) : t ∈ earlierChildSet C p ell (ell p) :=
    ⟨ht.1, Set.mem_Iio.mpr ((Set.mem_Iio.mp ht.2).trans (Set.mem_Iio.mp hc.2))⟩
  obtain ⟨prior, servePrior⟩ :=
    exists_window_working_earlier_at_numbers_atPower (within := within) later targets probes order coherence answer p ell hp c
      O clock clock0 side power σ powerLow powerHigh σ0 eps cap eps0 cap0 keptEps
      (fun t ht => zero t (Set.mem_Iio.mp (earlier t ht).2)) (fun t ht => prepare t (earlier t ht)) windowService backgrounds
  obtain ⟨δ, δ0, gap⟩ := childGapAt (C := C) p ell c
  obtain ⟨numbers, shift, weight, _, serve⟩ := exists_window_working_donor_at_numbers_atPower (within := within)
    later targets probes order coherence answer p ell c hp O 1 one_pos side eps cap eps0 cap0 keptEps δ δ0 gap
    (zero c (Set.mem_Iio.mp hc.2)) clock clock0 σ0 prior (prepare c hc) windowService backgrounds
  let L := advance + numbers.clock
  refine ⟨L, numbers.angle / 2, weight + 3, numbers.precision, half_pos numbers.positive_angle,
    numbers.positive_precision, ?_⟩
  intro Seed enter S hS seed
  obtain ⟨head, Q, hQ, reached⟩ := enter S hS seed
  obtain ⟨J, T, U, tail, hT, hU⟩ := servePrior Q hQ
  obtain ⟨strip, box, tracked, contains⟩ := hT.strips
  obtain ⟨N, M, parent, donor, chosen, up, parentTail, donorTail, _, paid, room, read⟩ := serve T
    hT.request hT.exact hT.precision_bound hT.fixed_angles hT.side_bound
    hT.control_clock hT.packet_clock hT.family_clock hT.listed U hU strip box tracked contains hT.marked
    power powerLow powerHigh hT.power_bound
  obtain ⟨parentPath, donorPath⟩ :=
    (reached.on_working_prefix_tail tail).working_parent_and_child room parentTail donorTail
  refine ⟨⟨M + N + (J + head), parent, chosen, up, advance, advance + shift,
    parentPath, donorPath, fun i => (read i).1, fun i => (read i).2.1,
    (by simpa only [L, max_comm, add_comm] using add_le_add_left paid.2.2 advance), div_le_div_of_nonneg_right paid.2.1 (by norm_num),
    fun i => ?_, fun i => (read i).2.2.2, paid.1⟩⟩
  rw [(read i).2.2.1]

#print axioms exists_window_working_negative_at_prefix_atPower

end Hilbert16.CleanRoom.JointGrowth.OwnAnswers
