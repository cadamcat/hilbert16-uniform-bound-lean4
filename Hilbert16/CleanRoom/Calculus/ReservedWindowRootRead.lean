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
import Hilbert16.CleanRoom.Calculus.ReservedWindowNegativeChild
import Hilbert16.CleanRoom.Calculus.ReservedWindowRoot
import Hilbert16.CleanRoom.Calculus.ReservedWindowRootFits
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.TerminalRootClock
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.ZeroLeafCofinalReach
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingLabelData
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawChartPaths
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWindowCertifiedHistories
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.FirstLeafRootRequest
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # The value read from the initial reserved answer -/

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
/-- The selected exact family at the root request serves an earlier
raw child of a first-negative exponent. The ordinary room shrinks
along the selected calculation and fits every requested raw.
Source: `03-separation.tex:91–112,1211–1287,1335–1427`; `04-calculus.tex:40–77,504–532`. -/
theorem exists_selectedWindowNegativeChild_fromRoot
    (laterFamilies : (H).LaterFamilies) (targets : (H).TargetFamilies) (probes : (H).ProbesAndAims)
    (order : ℕ) (coherence : PacketCoherence C order P.plan)
    (positive : C.tree.array.IsPositive) (ν : Retest.FlagExponent m)
    (negative : ∃ j : Fin m, (∀ i < j, exponentCoordinates m ν i = 0) ∧ exponentCoordinates m ν j < 0)
    {R₀ W : PacketRequest m n k b} (fits : ChainRootFitsAt C R₀ ν)
    (payment : PaysFiniteRequest (firstLeafRootRequest F R₀ (exponentCoordinates m ν)) W)
    (joinless : W.retainedJoins = ∅)
    {p : Fin m} (hp : p.val + 1 < m) (c : ℝ)
    (hc : c ∈ earlierChildSet C p (exponentCoordinates m ν) (exponentCoordinates m ν p))
    (window : ∀ bound : ℕ,
      ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ bound → Q.taylorOrder ≤ bound →
        (∀ j, Q.maximumJoinEpsilon j ≤ service.ceiling bound j) →
        ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets Q)
    (backgrounds : WindowBackgroundsIn V.chart near V.order)
    (S : ControlledHistoryFamily ((H).datum regime laterFamilies targets probes order coherence) W)
    (certified : ((H).datum regime laterFamilies targets probes order coherence).uniform_forward_anchors.certified W S)
    (exactS : S.Exact) (clock : ClockValuesAtMost S.family.threshold 0) :
    ∃ lead angle weight decay : ℝ, 0 < angle ∧ 0 < decay ∧
      Nonempty (WorkingLabelRead S p (exponentCoordinates m ν) c hp lead angle weight 2 decay) := by
  let D := (H).datum regime laterFamilies targets probes order coherence
  let ell := exponentCoordinates m ν
  obtain ⟨coupling, _, _, _⟩ := exists_uniform_root_coupling_on_bounds (D := D) payment.refines joinless S exactS
  have width : (2 : ℝ) ≤ W.collarWindowConstant := (le_max_right _ _).trans payment.collar
  let root : TerminalWorkingPrefix D C.firstBand ell := ⟨W, S, coupling, width, certified⟩
  have inside : W.ordinary.larger ⊆ R₀.ordinary.larger := payment.refines.2.2.2.2.2.2.2.2.2.2.2.2.1
  have first : C.firstBand ≤ p := by
    change C.firstBand.val ≤ p.val
    rw [C.firstBand_zero]
    exact Nat.zero_le _
  have tracked : WindowTrackedFamily V near growth S.family S.evaluation := by
    obtain ⟨_, _, held⟩ := certified
    exact held
  exact exists_selectedWindowNegativeChild laterFamilies targets probes order coherence ν fits
    (earlier_zeroSubtree_of_firstNegative positive negative) hp c hc window backgrounds first
    root inside tracked exactS clock (CofinalRoomAdvance.refl S)

#print axioms exists_selectedWindowNegativeChild_fromRoot

end Hilbert16.CleanRoom.JointGrowth.OwnAnswers
