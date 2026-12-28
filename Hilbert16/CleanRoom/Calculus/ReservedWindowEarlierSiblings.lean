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
import Hilbert16.CleanRoom.Calculus.FiniteCalculation
import Hilbert16.CleanRoom.Calculus.ReservedWindowCoupledDonor
import Hilbert16.CleanRoom.Calculus.ReservedWindowSelectedChild
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TerminalUpgradeAtWorkingCut
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.TerminalWorkingTail
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WorkingMeasuredSiblings
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawChartPaths
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.CleanRoom.Tools.JointLawWindowCertifiedHistories
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The measured earlier children in a reserved window -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation JointGrowth Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {D : PacketData C}
  {p : Fin m} {ell : Space m}

/-- Exact states and the parent clock bound restrict to the same tail. -/
theorem WorkingPrefixTail.exactAndClock {P Q : TerminalWorkingPrefix D p ell} {N : ℕ}
    (tail : WorkingPrefixTail P Q N) (exactP : P.source.Exact)
    {v : ℝ} (clock : ClockValuesAtMost P.source.family.threshold v) :
    Q.source.Exact ∧ ClockValuesAtMost Q.source.family.threshold v := by
  rcases P with ⟨R, old, coupling, window, certified⟩
  rcases Q with ⟨W, next, coupling', window', certified'⟩
  have request := tail.request
  dsimp only at request
  subst W
  have source := eq_of_heq tail.source
  dsimp only at source
  subst next
  exact ⟨old.reindexCofinal_exact _ (tendsto_add_atTop_nat N) exactP, clock⟩

namespace JointGrowth.OwnAnswers

variable {P : OwnAnswers V growth} {service : RoomService V near} {regime : PacketRegimeWitness C}
  {within : P.FirstRoomsIn service}

local notation "H" => (P.windowTrackedHistories service regime within)

set_option maxHeartbeats 4500000 in
/-- Each earlier sibling is selected at the actual ready parent after
reading its predecessors. The bounded window serves its continuation,
and the measured donor retains the parent's ready family on a tail.
Source: `03-separation.tex:91–112,1236–1264,1335–1427`; `04-calculus.tex:40–77,504–532`. -/
theorem exists_selectedWindowEarlierUpgrades
    (laterFamilies : (H).LaterFamilies) (targets : (H).TargetFamilies) (probes : (H).ProbesAndAims)
    (order : ℕ) (coherence : PacketCoherence C order P.plan)
    (focus : TerminalWorkingPrefix ((H).datum regime laterFamilies targets probes order coherence) p ell)
    (a : ℝ) (hp : p.val + 1 < m)
    (window : ∀ bound : ℕ,
      ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ bound → Q.taylorOrder ≤ bound →
        (∀ j, Q.maximumJoinEpsilon j ≤ service.ceiling bound j) →
        ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets Q)
    (backgrounds : WindowBackgroundsIn V.chart near V.order)
    (held : WindowTrackedFamily V near growth focus.source.family focus.source.evaluation)
    (exactFocus : focus.source.Exact)
    (clock : ClockValuesAtMost focus.source.family.threshold 0)
    (fits : ∀ c ∈ earlierChildSet C p ell a, ∀ ε (eps0 : 0 < ε),
      OrdinaryRoomFits C focus.request (childRequestAt C focus.request p ell c ε eps0))
    (zero : ∀ c ∈ earlierChildSet C p ell a, ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c)) :
    let D := (H).datum regime laterFamilies targets probes order coherence
    ∃ (N : ℕ) (Q : TerminalWorkingPrefix D p ell) (_ : WorkingEarlierUpgrades Q a),
      WorkingPrefixTail focus Q N ∧ Q.source.Exact ∧
      WindowTrackedFamily V near growth Q.source.family Q.source.evaluation ∧
      ClockValuesAtMost Q.source.family.threshold 0 := by
  dsimp only
  let D := (H).datum regime laterFamilies targets probes order coherence
  let ready (Q : TerminalWorkingPrefix D p ell) : Prop :=
    Q.request = focus.request ∧ Q.source.Exact ∧ WindowTrackedFamily V near growth Q.source.family Q.source.evaluation ∧
      ClockValuesAtMost Q.source.family.threshold 0
  have initial : ready focus := ⟨rfl, exactFocus, held, clock⟩
  obtain ⟨N, Q, upgrades, tail, _, exactQ, tracked, clockQ⟩ :=
    Cleanup.TerminalWorkingPrefix.exists_measured_earlierUpgrades focus a ready initial (by
      intro c hc parent hparent U
      obtain ⟨request, exactParent, trackedParent, clockParent⟩ := hparent
      let old := max (clockValue parent.coupling.control.far.threshold) (clockValue parent.coupling.coupled.bounds.threshold)
      have control : ClockValuesAtMost parent.coupling.control.far.threshold old :=
        fun e he hc => (le_clockValue he hc).trans (le_max_left _ _)
      have packet : ClockValuesAtMost parent.coupling.coupled.bounds.threshold old :=
        fun e he hc => (le_clockValue he hc).trans (le_max_right _ _)
      have room ε eps0 : OrdinaryRoomFits C parent.request (childRequestAt C parent.request p ell c ε eps0) := by
        rw [request]
        exact fits c hc ε eps0
      obtain ⟨_, donor, _, step, _, heldDonor, _, _, controlDonor, packetDonor, inner⟩ :=
        exists_selectedCoupledChild laterFamilies targets probes order coherence parent c hp U window
          backgrounds trackedParent room control packet clockParent
      obtain ⟨M, T, upgrade, tail, trackedT⟩ :=
        measureZeroChild_of_coupledWindow laterFamilies targets probes order coherence parent donor
          step exactParent trackedParent heldDonor (zero c hc) control controlDonor packetDonor inner
      obtain ⟨exactT, clockT⟩ := tail.exactAndClock exactParent clockParent
      exact ⟨M, T, upgrade, tail, tail.request.trans request, exactT, trackedT, clockT⟩)
  exact ⟨N, Q, upgrades, tail, exactQ, tracked, clockQ⟩

#print axioms exists_selectedWindowEarlierUpgrades

end JointGrowth.OwnAnswers

end Hilbert16.CleanRoom
