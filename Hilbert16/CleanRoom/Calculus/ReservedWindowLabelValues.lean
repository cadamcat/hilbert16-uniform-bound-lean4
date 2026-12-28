import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.RecedingWindowLabelResponse
import Hilbert16.CleanRoom.Calculus.ReservedLabelEstimate
import Hilbert16.CleanRoom.Calculus.ReservedWindowRootFits
import Hilbert16.CleanRoom.Calculus.ReservedWindowRootRead
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.Calculus.WindowWorkingSeed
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
import Hilbert16.Separation.FirstLeafRootRequest
import Hilbert16.Separation.SuccessorFamilies
/-! # The common value estimate from the reserved root answer -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.OwnAnswers

open Set Filter Hilbert16.Blueprint Hilbert16.Separation Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {P : OwnAnswers V growth}
  {service : RoomService V near} {regime : PacketRegimeWitness C} {within : P.FirstRoomsIn service}
  {W W' : PacketRequest m n k b} {ι : Type}

local notation "H" => (P.windowTrackedHistories service regime within)

set_option maxHeartbeats 4500000 in
/-- The selected answer at the first-band request serves a common value
estimate for an earlier child along a first-negative exponent. The
ordinary room and point lift are fixed at that answer, and the donor
chain is selected on the exact family through the tested points.
Source: `03-separation.tex:91–112,1211–1299,1335–1427`; `04-calculus.tex:40–77,494–537`. -/
theorem labelValueDecayInnerPastPower_of_reservedWindow
    (laterFamilies : (H).LaterFamilies) (targets : (H).TargetFamilies) (probes : (H).ProbesAndAims)
    (order : ℕ) (coherence : PacketCoherence C order P.plan)
    (positive : C.tree.array.IsPositive) (ν : Retest.FlagExponent m)
    (negative : ∃ j : Fin m, (∀ i < j, exponentCoordinates m ν i = 0) ∧ exponentCoordinates m ν j < 0)
    (R₀ : PacketRequest m n k b) (fits : ChainRootFitsAt C R₀ ν) (joinless : R₀.retainedJoins = ∅)
    (p : Fin m) (hp : p.val + 1 < m) (c : ℝ)
    (hc : c ∈ earlierChildSet C p (exponentCoordinates m ν) (exponentCoordinates m ν p))
    (window : ∀ bound : ℕ,
      ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ bound → Q.taylorOrder ≤ bound →
        (∀ j, Q.maximumJoinEpsilon j ≤ service.ceiling bound j) →
        ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets Q)
    (backgrounds : WindowBackgroundsIn V.chart near V.order)
    (A : ControlledPacketTests F b W ι) (marks : ι → Bool → Fin m → Tag)
    (side width : ℝ) {liftRoom : Set (ComplexSpace n)} (liftFits : liftRoom ⊆ near)
    (lift : WindowTrackedPointsAlongWithGeometry P liftRoom
      (P.first (firstLeafRootRequest F R₀ (exponentCoordinates m ν))) A marks side width)
    (B : ControlledPacketTests F b W' ι) (E : ∀ i, PacketEvaluation C (B.test i))
    (same : ∀ i, (A.test i).SameInputs (B.test i)) (liftEq : ∀ i, marks i = (E i).lift)
    (H₀ : RateThreshold m) (sign : Bool)
    (domains : ∀ i, ((B.test i).geometry.room sign p).domain ⊆ ((A.test i).geometry.room sign p).domain)
    (sides : ∀ i u, ((B.test i).geometry.room sign p).start < u →
      ((A.test i).geometry.room sign p).start < u →
      ((B.test i).geometry.room sign p).side u = ((A.test i).geometry.room sign p).side u)
    (covers : ∀ i, (B.test i).admittedRegion H₀ sign p .fringe ⊆
      (E i).domain sign (PacketLabel.child p (prefixCoefficients (exponentCoordinates m ν) p) c)) :
    ∃ q : ℕ, LabelValueDecayInnerPastPowerFrom B E sign p
      (PacketLabel.child p (prefixCoefficients (exponentCoordinates m ν) p) c)
      (1 / ((q : ℝ) + 1)) ((q : ℝ) + 1) 2 (1 / ((q : ℝ) + 1)) ((q : ℝ) + 1)
      (leafThreshold H₀ q) (fun i => (A.test i).workingAnchor - W.backstep) (q : ℝ) := by
  let D := (H).datum regime laterFamilies targets probes order coherence
  let ask := firstLeafRootRequest F R₀ (exponentCoordinates m ν)
  let a := P.first ask
  let R := P.answers.working a
  let Seed (S : ControlledHistoryFamily D R) : Prop :=
    (H).certified R S ∧ S.Exact ∧ ClockValuesAtMost S.family.threshold 0
  refine labelValueDecayInnerPastPower_of_receding_workingCut_paired Seed A marks B E same liftEq H₀
    sign p (exponentCoordinates m ν) c hp 2 le_rfl domains sides ?_ ?_ covers
  · intro i z room height below recedes ready
    obtain ⟨ψ, S, mono, certified, exactS, _, _, _, clock, _, _, buffer, behind, read⟩ :=
      exists_exact_receding_window_working_seed_on_answer (within := within) a A marks side width liftFits lift
        sign p i z room height below recedes ready
    exact ⟨ψ, S, mono, ⟨certified, exactS, clock⟩, buffer, behind, read⟩
  · intro S hS
    obtain ⟨certified, exactS, clock⟩ := hS
    exact exists_selectedWindowNegativeChild_fromRoot laterFamilies targets probes order coherence positive ν negative
      fits (P.paid ask) ((P.joins ask).trans joinless) hp c hc window backgrounds S certified exactS clock

#print axioms labelValueDecayInnerPastPower_of_reservedWindow

end Hilbert16.CleanRoom.JointGrowth.OwnAnswers
