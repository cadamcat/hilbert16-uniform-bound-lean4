import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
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
import Hilbert16.CleanRoom.Calculus.WindowWorkingPrefixNumbers
import Hilbert16.CleanRoom.Calculus.ZeroLeafCofinalReach
import Hilbert16.CleanRoom.Calculus.ZeroLeafEarlierNumbers
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingEarlierNumbers
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawChartPaths
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWindowCertifiedHistories
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.UniformFamilies
/-! # The earlier working-cut children on one cofinal tail

Source: 03-separation.tex:91–112,1065–1116,1211–1287,1335–1354.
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
/-- Serve every earlier child of the given target on one cofinal tail. -/
theorem exists_window_working_earlier_at_numbers_atPower (later : (H).LaterFamilies) (targets : (H).TargetFamilies)
    (probes : (H).ProbesAndAims) (order : ℕ) (coherence : PacketCoherence C order P.plan)
    (answer : P.answers.Answer) (p : Fin m) (ell : Space m) (hp : p.val + 1 < m) (target : ℝ)
    (O : OrdinaryRoom n b) (clock : ℝ) (clock0 : 0 ≤ clock)
    (side power σ : ℝ) (powerLow : 2 < power) (powerHigh : power ≤ V.power) (σ0 : 0 < σ)
    (eps cap : Fin m → ℝ) (eps0 : ∀ j, 0 < eps j) (cap0 : ∀ j, 0 < cap j)
    (keptEps : ∀ j ∈ (P.answers.working answer).retainedJoins, eps j ≤ (P.answers.working answer).maximumJoinEpsilon j)
    (zero : ∀ c ∈ earlierChildSet C p ell target, ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c))
    (prepare : ∀ c ∈ earlierChildSet C p ell target, ∀ ε : ℝ, 0 < ε →
      P.answers.PreciseLaterAt answer (childRequestAt C (P.answers.working answer) p ell c 1 one_pos)
        eps (fun j => min (cap j) ε))
    (windowService : ∀ (T : ℕ) (Q : PacketRequest m n k b), Q.jetOrder ≤ T → Q.taylorOrder ≤ T →
      (∀ j, Q.maximumJoinEpsilon j ≤ service.ceiling T j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets Q)
    (backgrounds : WindowBackgroundsIn V.chart near V.order) :
    let D := (H).datum regime later targets probes order coherence
    let R := P.answers.working answer
    ∃ number : ∀ c ∈ earlierChildSet C p ell target, EarlierUpgradeNumbers,
      ∀ P₀ : TerminalWorkingPrefix D p ell,
        WindowWorkingPrefixWithNumbers V near growth O R clock side power σ eps P₀ →
        ∃ (N : ℕ) (Q : TerminalWorkingPrefix D p ell) (U : WorkingEarlierUpgrades Q target),
          WorkingPrefixTail P₀ Q N ∧ WindowWorkingPrefixWithNumbers V near growth O R clock side power σ eps Q ∧
          ∀ c (hc : c ∈ earlierChildSet C p ell target), (number c hc).PaysWorking (U c hc) := by
  dsimp only
  let D := (H).datum regime later targets probes order coherence
  let R := P.answers.working answer
  let ready : TerminalWorkingPrefix D p ell → Prop :=
    WindowWorkingPrefixWithNumbers V near growth O R clock side power σ eps
  have prepareEarlier c (hc : c ∈ earlierChildSet C p ell target)
      (prior : ∀ t ∈ earlierChildSet C p ell c, EarlierUpgradeNumbers) :
      ∃ numbers : EarlierUpgradeNumbers, ∀ P₀ : TerminalWorkingPrefix D p ell, ready P₀ →
        ∀ U : WorkingEarlierUpgrades P₀ c,
          (∀ t (ht : t ∈ earlierChildSet C p ell c), (prior t ht).PaysWorking (U t ht)) →
          ∃ (N : ℕ) (Q : TerminalWorkingPrefix D p ell) (up : WorkingChildUpgrade Q c),
            WorkingPrefixTail P₀ Q N ∧ ready Q ∧ numbers.PaysWorking up := by
    obtain ⟨δ, δ0, gap⟩ := childGapAt (C := C) p ell c
    obtain ⟨numbers, _, _, _, build⟩ := exists_window_working_donor_at_numbers_atPower (within := within) later targets probes
      order coherence answer p ell c hp O 1 one_pos side eps cap eps0 cap0 keptEps δ δ0 gap
      (zero c hc) clock clock0 σ0 prior (prepare c hc) windowService backgrounds
    refine ⟨numbers, fun P₀ hP U hU => ?_⟩
    obtain ⟨strip, box, tracked, contains⟩ := hP.strips
    obtain ⟨N, M, Q, _, _, up, tail, _, rate, paid, _, _⟩ := build P₀ hP.request hP.exact hP.precision_bound
      hP.fixed_angles hP.side_bound hP.control_clock hP.packet_clock hP.family_clock hP.listed U hU
      strip box tracked contains hP.marked power powerLow powerHigh hP.power_bound
    exact ⟨M + N, Q, up, tail, hP.on_tail tail rate, paid⟩
  exact exists_working_earlierUpgrades_with_numbers target ready prepareEarlier

#print axioms exists_window_working_earlier_at_numbers_atPower

end Hilbert16.CleanRoom.JointGrowth.OwnAnswers
